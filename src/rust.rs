use super::{
    bounds::Span,
    eval::{Machine, clip},
    expr::{Call, Expr, Name, Num, Str, Sym, int, list, mul, negative, pow, ratio, raw, small},
    gaps::gaps,
    range::{Range, number_range, range},
    real::{Point, Real, is_zero, settled},
    simplify::{Dice, Facts, multiple},
};
use anyhow::{Result, anyhow, bail, ensure};
use dashu::rational::RBig;
use std::collections::{BTreeMap, BTreeSet};

// How tightly a piece of code holds together. Weaker text gets brackets
const LOOSE: u8 = 0;
const SUM: u8 = 1;
const PRODUCT: u8 = 2;
const TIGHT: u8 = 3;
const CALL: u8 = 4;

struct Input {
    name: Name,
    lo: f64,
    hi: f64,
    bounds: Range,
}

struct Job {
    name: String,
    outputs: Vec<Expr>,
    // The shape of a list result. A single number has none
    many: bool,
    inputs: Vec<Input>,
    single: bool,
    facts: Facts,
}

struct Writer {
    ty: &'static str,
}

impl Job {
    fn ty(&self) -> &'static str {
        if self.single { "f32" } else { "f64" }
    }
}

pub fn round(x: f64, ty: &str) -> f64 {
    if ty == "f32" { x as f32 as f64 } else { x }
}

// Rounding to 0 or infinity would quietly change the formula
fn fits(x: f64, ty: &str) -> bool {
    let x = round(x, ty);
    x.is_finite() && x != 0.0
}

fn plain(x: f64) -> String {
    let text = format!("{x:?}");
    text.strip_suffix(".0").unwrap_or(&text).into()
}

pub fn at_place(names: &[Name], row: &[f64]) -> String {
    let each = names.iter().zip(row);
    let all: Vec<String> = each.map(|(n, x)| format!("{n} = {}", plain(*x))).collect();
    all.join(", ")
}

// Input names start with a letter. Generated locals use the leading underscore.
fn rust_name(s: &str) -> bool {
    const KEYWORDS: &[&str] = &[
        "as", "break", "const", "continue", "crate", "else", "enum", "extern", "false", "fn",
        "for", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref",
        "return", "self", "Self", "static", "struct", "super", "trait", "true", "type", "unsafe",
        "use", "where", "while", "async", "await", "dyn", "abstract", "become", "box", "do",
        "final", "gen", "macro", "override", "priv", "try", "typeof", "unsized", "virtual",
        "yield",
    ];
    s.starts_with(|c: char| c.is_ascii_alphabetic())
        && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        && !KEYWORDS.contains(&s)
}

fn read(args: &[Expr], named: bool) -> Result<Job> {
    let mut args = args.to_vec();
    let name = if named {
        let Str(s) = args.remove(0) else {
            bail!("Rust needs a name first, as in Rust[\"spring\", x, {{t, 0, 10}}]");
        };
        let good = s.starts_with(|c: char| c.is_ascii_lowercase()) && rust_name(&s);
        ensure!(good, "{s} is not a Rust function name");
        s.to_string()
    } else {
        String::new()
    };
    let mut precision = None;
    let mut plain = vec![];
    for a in args {
        if let Str(s) = &a
            && matches!(&**s, "f32" | "f64")
        {
            ensure!(precision.is_none(), "Give only one precision, f32 or f64");
            precision = Some(&**s == "f32");
        } else {
            plain.push(a);
        }
    }
    let mut args = plain;
    let single = precision.unwrap_or(false);
    ensure!(!args.is_empty(), "The formula is missing");
    let e = args.remove(0);
    let mut outputs = vec![];
    fn open(e: &Expr, out: &mut Vec<Expr>) {
        match e {
            Call(h, all) if &**h == "List" => all.iter().for_each(|a| open(a, out)),
            _ => out.push(e.clone()),
        }
    }
    open(&e, &mut outputs);
    ensure!(!outputs.is_empty(), "The formula is empty");
    let mut inputs: Vec<Input> = vec![];
    for r in &args {
        let [Sym(x), lo, hi] = r.args() else {
            bail!("Every input needs a range such as {{t, 0, 10}}, not {r}");
        };
        let end = |e: &Expr| {
            settled(e, &Point::new(), 20)
                .map(|v| v.to_f64().value())
                .ok_or_else(|| anyhow!("{e} is not a number"))
        };
        ensure!(!named || rust_name(x), "{x} is not a Rust name");
        ensure!(
            !inputs.iter().any(|i| &i.name == x),
            "{x} has more than one range"
        );
        let ty = if single { "f32" } else { "f64" };
        for e in [lo, hi] {
            let fine = e.is_zero() || fits(end(e)?, ty);
            ensure!(fine, "{} does not fit in {ty}", clip(e));
        }
        // Cover both the requested endpoints and the values the target type can store.
        let (lower, upper) = (number_range(lo)?.lo, number_range(hi)?.hi);
        ensure!(
            matches!(super::eval::sign_of(&(hi - lo)), Some(0 | 1)),
            "The range of {x} is upside down or its order is unknown"
        );
        let (lo, hi) = (end(lo)?, end(hi)?);
        ensure!(lo <= hi, "The range of {x} is upside down");
        inputs.push(Input {
            name: x.clone(),
            lo,
            hi,
            bounds: range(lower.min(round(lo, ty)), upper.max(round(hi, ty))),
        });
    }
    let mut missing: BTreeSet<Name> = outputs.iter().flat_map(|o| o.letters()).collect();
    for i in &inputs {
        missing.remove(&i.name);
    }
    if !missing.is_empty() {
        let all: Vec<&str> = missing.iter().map(|m| &**m).collect();
        bail!("No range for {}", all.join(", "));
    }
    // Generated functions cannot rely on assumptions outside their input ranges.
    let mut facts = Facts::default();
    for i in &inputs {
        let x = Sym(i.name.clone());
        facts.learn(&raw(
            "LessEqual",
            vec![
                Num(RBig::try_from(i.bounds.lo).map_err(|_| anyhow!("Unbounded input"))?),
                x.clone(),
            ],
        ));
        facts.learn(&raw(
            "LessEqual",
            vec![
                x,
                Num(RBig::try_from(i.bounds.hi).map_err(|_| anyhow!("Unbounded input"))?),
            ],
        ));
    }
    for o in &outputs {
        check_remainders(o, &facts)?;
    }
    Ok(Job {
        name,
        outputs,
        many: e.is("List"),
        inputs,
        single,
        facts,
    })
}

// rem_euclid agrees with Mod only above 0
fn check_remainders(e: &Expr, facts: &Facts) -> Result<()> {
    if e.is("Mod") && !facts.is_positive(&e.args()[1]) {
        bail!(
            "The remainder in {} needs a divisor that stays above 0 on its range",
            clip(e)
        );
    }
    e.args().iter().try_for_each(|a| check_remainders(a, facts))
}

struct Row {
    at: Vec<f64>,
    want: Vec<f64>,
    // Above or below 0, yet too close to it for the type
    faded: Vec<bool>,
}

struct Table {
    rows: Vec<Row>,
    // What the check could not promise
    remarks: Vec<String>,
}

fn answers(job: &Job, names: &[Name], at: Vec<f64>) -> Result<Row> {
    let ty = job.ty();
    let at: Vec<f64> = at.into_iter().map(|x| round(x, ty)).collect();
    let real = Real::new(200);
    let exact = at.iter().map(|x| real.float(*x));
    let point: Point = names.iter().cloned().zip(exact).collect();
    let (mut want, mut faded) = (vec![], vec![]);
    for o in &job.outputs {
        let Some(v) = settled(o, &point, 40) else {
            bail!(
                "{} has no finite value at {}. Handle that case or change the range",
                clip(o),
                at_place(names, &at)
            );
        };
        let x = v.to_f64().value();
        ensure!(
            round(x, ty).is_finite(),
            "{} is too big for {ty} at {}. Change the range",
            clip(o),
            at_place(names, &at)
        );
        faded.push(!is_zero(&v) && round(x, ty) == 0.0);
        want.push(x);
    }
    Ok(Row { at, want, faded })
}

// Inputs and outputs at the ends of every range, at 0 and in between
fn table(m: &Machine, job: &Job) -> Result<Table> {
    let mut dice = Dice(0x9E37_79B9_7F4A_7C15);
    let mut inside = || -> Vec<f64> {
        job.inputs
            .iter()
            .map(|i| {
                let u = dice.next();
                let width = i.hi - i.lo;
                if width.is_finite() {
                    (i.lo + width * u).clamp(i.lo, i.hi)
                } else {
                    i.lo * (1.0 - u) + i.hi * u
                }
            })
            .collect()
    };
    let mut places = vec![
        job.inputs.iter().map(|i| i.lo).collect::<Vec<f64>>(),
        job.inputs.iter().map(|i| i.hi).collect(),
    ];
    for (k, i) in job.inputs.iter().enumerate() {
        // With one input the two rows above are its ends
        let mut edges = if job.inputs.len() == 1 {
            vec![]
        } else {
            vec![i.lo, i.hi]
        };
        if i.lo < 0.0 && i.hi > 0.0 {
            edges.push(0.0);
        }
        for e in edges {
            let mut row = inside();
            row[k] = e;
            places.push(row);
        }
    }
    while places.len() < 24 && !job.inputs.is_empty() {
        places.push(inside());
    }
    let names: Vec<Name> = job.inputs.iter().map(|i| i.name.clone()).collect();
    let mut rows = vec![];
    for at in places {
        rows.push(answers(job, &names, at)?);
    }
    let (spots, mut remarks) = check_range(m, job, &names, &rows)?;
    for (at, near) in spots {
        for step in [1e3, 1.0, 1e-3] {
            let mut row = vec![];
            for (k, i) in job.inputs.iter().enumerate() {
                row.push((at[k] + (near[k] - at[k]) * step).clamp(i.lo, i.hi));
            }
            rows.push(answers(job, &names, row)?);
        }
    }
    let ty = job.ty();
    for (k, o) in job.outputs.iter().enumerate() {
        let Some(row) = rows.iter().find(|r| r.faded[k]) else {
            continue;
        };
        ensure!(
            rows.iter().any(|r| round(r.want[k], ty) != 0.0),
            "{} does not fit in {ty}. All its sampled values round to zero",
            clip(o)
        );
        let place = at_place(&names, &row.at);
        let note = format!("Results too small for {ty} come out as 0, such as at {place}");
        if !remarks.contains(&note) {
            remarks.push(note);
        }
    }
    Ok(Table { rows, remarks })
}

// Every output needs a value that fits all over the range. Samples can miss a pole or a narrow peak.
// Gives the places where the size could not be limited, each with one next to it
type Spots = Vec<(Vec<f64>, Vec<f64>)>;

fn check_range(
    m: &Machine,
    job: &Job,
    names: &[Name],
    rows: &[Row],
) -> Result<(Spots, Vec<String>)> {
    let range: Vec<Range> = job.inputs.iter().map(|i| i.bounds).collect();
    let span = Span {
        names,
        range: &range,
        ty: job.ty(),
        sums: &taken_sums(&job.outputs),
    };
    let (mut open, mut remarks) = (vec![], vec![]);
    for o in &job.outputs {
        let known = gaps(o).is_some();
        if known {
            let none = m.no_value(o, &job.facts, m.seconds);
            if let Some(place) = none.map_err(|e| anyhow!("{}: {e}", clip(o)))? {
                bail!(
                    "{} has no finite value {place}. Handle that case or change the range",
                    clip(o)
                );
            }
        }
        if !known || o.has_head(&["Gamma", "Factorial", "Zeta", "Binomial"]) {
            remarks.push(format!(
                "Only the samples of {} were checked, not the places between them",
                clip(o)
            ));
            continue;
        }
        for spot in span.follow(o, rows.iter().map(|r| r.at.as_slice()))? {
            open.push((at_place(names, &spot.at), spot));
        }
    }
    // Two places are enough to show, the shortest ones first
    open.sort_by_key(|(text, _)| (text.len(), text.clone()));
    open.dedup_by(|a, b| a.0 == b.0);
    if !open.is_empty() {
        let mut all: Vec<&str> = open.iter().take(2).map(|(text, _)| &**text).collect();
        if open.len() > 2 {
            all.push("other places");
        }
        remarks.push(format!(
            "Near {} the size was only sampled",
            all.join(" and ")
        ));
    }
    let spots = open.into_iter().take(2).map(|(_, s)| (s.at, s.near));
    Ok((spots.collect(), remarks))
}

// The sums that functions take, such as x - 1/3 in Sin[x - 1/3]
fn taken_sums(outputs: &[Expr]) -> Vec<Expr> {
    fn look(e: &Expr, out: &mut Vec<Expr>) {
        for (i, a) in e.args().iter().enumerate() {
            let taken = match e.head() {
                "Plus" | "Times" | "List" => false,
                "Power" => i == 1,
                _ => true,
            };
            if taken && a.is("Plus") && !out.contains(a) {
                out.push(a.clone());
            }
            look(a, out);
        }
    }
    let mut out = vec![];
    outputs.iter().for_each(|o| look(o, &mut out));
    out
}

// 3 x - 1 and x - 1/3 round differently, which ruins Sin[x - 1/3]/(3 x - 1) near 1/3.
// So a factor that is a multiple of a sum some function takes is written with that sum
pub fn line_up(e: &Expr, sums: &[Expr], ty: &str) -> Expr {
    let Call(h, args) = e else { return e.clone() };
    if !e.is("Times") && !e.is("Power") {
        return Call(
            h.clone(),
            args.iter().map(|a| line_up(a, sums, ty)).collect(),
        );
    }
    let (n, rest) = e.split_number();
    let mut number = Num(n);
    let mut factors = vec![];
    for f in rest.factors() {
        let (b, k) = f.base_power();
        let mut base = line_up(&b, sums, ty);
        // Cosh can overflow while its reciprocal still fits.
        if base.is("Cosh") && k == int(-1) {
            let down = raw(
                "Power",
                vec![Sym("E".into()), -raw("Abs", base.args().to_vec())],
            );
            let square = raw("Power", vec![down.clone(), int(2)]);
            let bottom = raw("Plus", vec![int(1), square]);
            factors.push(raw(
                "Times",
                vec![int(2), down, raw("Power", vec![bottom, int(-1)])],
            ));
            continue;
        }
        let whole = b.is("Plus") && k.num().is_some_and(|k| k.is_int());
        let same = sums.iter().find_map(|s| Some((s, multiple(&b, s)?)));
        if let Some((sum, times)) = same.filter(|_| whole) {
            let new = mul(vec![number.clone(), pow(Num(times), k.clone())]);
            if new.num().is_some_and(|n| fits(n.to_f64().value(), ty)) {
                (base, number) = (sum.clone(), new);
            }
        }
        factors.push(if k.is_one() {
            base
        } else {
            raw("Power", vec![base, line_up(&k, sums, ty)])
        });
    }
    if !number.is_one() {
        factors.insert(0, number);
    }
    if factors.len() > 1 {
        raw("Times", factors)
    } else {
        factors.remove(0)
    }
}

// Parts used more than once get their own line, smallest first
fn share(outputs: &[Expr]) -> (Vec<(Expr, Expr)>, Vec<Expr>) {
    fn count(e: &Expr, seen: &mut BTreeMap<Expr, usize>) {
        let Call(h, args) = e else { return };
        let n = seen.entry(e.clone()).or_default();
        *n += 1;
        // Share a whole choice, never an operation guarded by its test.
        if *n == 1 && &**h != "Piecewise" {
            args.iter().for_each(|a| count(a, seen));
        }
    }
    let mut seen = BTreeMap::new();
    outputs.iter().for_each(|o| count(o, &mut seen));
    let mut parts: Vec<Expr> = seen
        .into_iter()
        .filter(|(e, n)| {
            let plain = e.is("Times")
                && e.args().len() == 2
                && e.args()[0].num().is_some()
                && e.args()[1].args().is_empty();
            let list = e.is("List") || e.letters().is_empty();
            *n > 1 && !plain && !list
        })
        .map(|(e, _)| e)
        .collect();
    parts.sort_by_key(|e| e.size());
    let mut named: Vec<(Expr, Expr)> = vec![];
    for p in parts {
        let body = put(&p, &named);
        named.push((p, body));
    }
    let out = outputs.iter().map(|o| put(o, &named)).collect();
    // Largest first, so the biggest shared part wins
    (
        named
            .iter()
            .enumerate()
            .map(|(i, (_, body))| (part_name(i), body.clone()))
            .collect(),
        out,
    )
}

fn part_name(i: usize) -> Expr {
    Sym(format!("_part{i}").as_str().into())
}

fn put(e: &Expr, named: &[(Expr, Expr)]) -> Expr {
    if let Some(i) = named.iter().rposition(|n| n.0 == *e) {
        return part_name(i);
    }
    match e {
        Call(h, args) => Call(h.clone(), args.iter().map(|a| put(a, named)).collect()),
        _ => e.clone(),
    }
}

// Both the range check and the writer must multiply the same factors before dividing.
pub fn coefficient(n: &RBig, ty: &str) -> (Expr, Option<Expr>) {
    let up = Num(RBig::from(n.numerator().clone()));
    // 0.35 stays 0.35, and 1/3 becomes a division
    let short = n.to_f64().value();
    let clean = RBig::from_str_decimal(&format!("{short}")).is_ok_and(|x| x == *n);
    // Long whole numbers round, so dividing them adds an error
    let long = |k: f64| {
        k.abs()
            > if ty == "f32" {
                16777216.0
            } else {
                9007199254740992.0
            }
    };
    let parts = [
        n.numerator().to_f64().value(),
        n.denominator().to_f64().value(),
    ];

    if clean || parts.into_iter().any(long) {
        (Num(n.clone()), None)
    } else {
        let down = Num(RBig::from(dashu::integer::IBig::from(
            n.denominator().clone(),
        )));
        (up, Some(down))
    }
}

pub fn ordered_terms(args: &[Expr]) -> Vec<Expr> {
    let mut terms = args.to_vec();
    terms.sort_by_key(|t| (t.num().is_some(), t.leading_minus()));
    terms
}

impl Writer {
    // The shortest text that reads back as the same number
    fn number(&self, x: f64) -> String {
        if self.ty == "f32" {
            format!("{:?}", x as f32)
        } else {
            format!("{x:?}")
        }
    }

    fn write(&self, e: &Expr, need: u8) -> Result<String> {
        let (text, own) = self.text(e)?;
        Ok(if own < need {
            format!("({text})")
        } else {
            text
        })
    }

    // A method call and the first branch of an if need to know the type of a bare number
    fn typed(&self, e: &Expr, need: u8) -> Result<String> {
        let Num(n) = e else {
            return self.write(e, need);
        };
        let text = format!("{}_{}", self.write(e, LOOSE)?, self.ty);
        Ok(if negative(n) && need == CALL {
            format!("({text})")
        } else {
            text
        })
    }

    fn on(&self, e: &Expr) -> Result<String> {
        self.typed(e, CALL)
    }

    fn text(&self, e: &Expr) -> Result<(String, u8)> {
        let (head, args) = match e {
            Num(n) => {
                let x = n.to_f64().value();
                let fine = n.is_zero() || fits(x, self.ty);
                ensure!(fine, "{} does not fit in {}", clip(e), self.ty);
                return Ok((self.number(x), if negative(n) { PRODUCT } else { CALL }));
            }
            Sym(s) if &**s == "Pi" => return Ok((format!("std::{}::consts::PI", self.ty), CALL)),
            Sym(s) if &**s == "E" => return Ok((format!("std::{}::consts::E", self.ty), CALL)),
            Sym(s) if super::expr::CONSTANTS.contains(&&**s) => {
                let v = settled(e, &Point::new(), 20).unwrap();
                return Ok((self.number(v.to_f64().value()), CALL));
            }
            Sym(s) => return Ok((s.to_string(), CALL)),
            Str(_) => bail!("Text has no place in a formula"),
            Call(h, args) => (&**h, args),
        };
        let method = match head {
            "Log" => "ln",
            "Abs" => "abs",
            "Floor" => "floor",
            "Ceiling" => "ceil",
            "Round" => "round_ties_even",
            "Sin" => "sin",
            "Cos" => "cos",
            "Tan" => "tan",
            "ArcSin" => "asin",
            "ArcCos" => "acos",
            "ArcTan" => "atan",
            "Sinh" => "sinh",
            "Cosh" => "cosh",
            "Tanh" => "tanh",
            "ArcSinh" => "asinh",
            "ArcCosh" => "acosh",
            "ArcTanh" => "atanh",
            _ => "",
        };
        if !method.is_empty() && args.len() == 1 {
            return Ok((format!("{}.{method}()", self.on(&args[0])?), CALL));
        }
        Ok(match head {
            "Plus" => {
                let terms = ordered_terms(args);
                let mut out = String::new();
                for t in &terms {
                    let minus = t.leading_minus() && !t.is("Plus");
                    let part = self.write(&if minus { -t } else { t.clone() }, PRODUCT)?;
                    out += match (out.is_empty(), minus) {
                        (true, true) => "-",
                        (true, false) => "",
                        (_, true) => " - ",
                        _ => " + ",
                    };
                    out += &part;
                }
                (out, SUM)
            }
            "Times" | "Power" => return self.product(e),
            "ArcTan" => {
                // -u is -0.0 at u = 0, and atan2 answers that with -Pi. Adding 0.0 makes it a plain 0
                let y = match &args[1] {
                    Num(_) => self.on(&args[1])?,
                    y => format!("({} + 0.0)", self.write(y, SUM)?),
                };
                (format!("{y}.atan2({})", self.write(&args[0], LOOSE)?), CALL)
            }
            "Mod" => (
                format!(
                    "{}.rem_euclid({})",
                    self.on(&args[0])?,
                    self.write(&args[1], LOOSE)?
                ),
                CALL,
            ),
            "Max" | "Min" => {
                let mut out = self.on(&args[args.len() - 1])?;
                for a in args[..args.len() - 1].iter().rev() {
                    out += &format!(".{}({})", head.to_lowercase(), self.write(a, LOOSE)?);
                }
                (out, CALL)
            }
            "Piecewise" => {
                let mut out = String::new();
                for c in args[0].args() {
                    out += &format!(
                        "if {} {{ {} }} else ",
                        self.when(&c.args()[1])?,
                        self.typed(&c.args()[0], LOOSE)?
                    );
                }
                let last = args.get(1).cloned().unwrap_or(int(0));
                (format!("{out}{{ {} }}", self.write(&last, LOOSE)?), LOOSE)
            }
            // Rust's signum(0.0) is 1
            "Sign" | "UnitStep" => {
                let x = self.write(&args[0], SUM)?;
                let ty = self.ty;
                (
                    if head == "Sign" {
                        format!(
                            "if {x} > 0.0 {{ 1.0_{ty} }} else if {x} < 0.0 {{ -1.0 }} else {{ 0.0 }}"
                        )
                    } else {
                        format!("if {x} >= 0.0 {{ 1.0_{ty} }} else {{ 0.0 }}")
                    },
                    LOOSE,
                )
            }
            _ => bail!("No Rust for {head}. Rewrite the formula without it"),
        })
    }

    fn product(&self, e: &Expr) -> Result<(String, u8)> {
        if e.leading_minus() {
            return Ok((format!("-{}", self.write(&-e, PRODUCT)?), PRODUCT));
        }
        let (n, rest) = e.split_number();
        let (mut top, mut bottom) = (vec![], vec![]);
        let (up, down) = coefficient(&n, self.ty);
        if !up.is_one() {
            top.push(self.write(&up, TIGHT)?);
        }
        if let Some(down) = down {
            bottom.push(self.write(&down, TIGHT)?);
        }
        let mut factors = rest.factors();
        // Sign[u] Abs[u]^(1/3) is the real cube root of u
        for sign in rest.factors() {
            let Some(u) = sign.args().first().filter(|_| sign.is("Sign")) else {
                continue;
            };
            let root = pow(raw("Abs", vec![u.clone()]), ratio(1, 3));
            if factors.contains(&root) {
                factors.retain(|f| *f != root && *f != sign);
                top.push(self.power(u, &ratio(1, 3))?);
            }
        }
        for f in factors {
            if f.is_one() {
                continue;
            }
            let (b, k) = f.base_power();
            let down = f.is("Power") && !b.is_sym("E") && k.num().is_some_and(negative);
            if down {
                bottom.push(self.power(&b, &-&k)?);
            } else if f.is("Power") {
                top.push(self.power(&b, &k)?);
            } else {
                top.push(self.write(&f, TIGHT)?);
            }
        }
        let own = if top.len() + bottom.len() == 1 && bottom.is_empty() {
            CALL
        } else {
            PRODUCT
        };
        let mut out = if top.is_empty() {
            "1.0".to_string()
        } else {
            top.join(" * ")
        };
        if bottom.len() == 1 {
            out += &format!(" / {}", bottom[0]);
        } else if bottom.len() > 1 {
            out += &format!(" / ({})", bottom.join(" * "));
        }
        Ok((out, own))
    }

    fn power(&self, b: &Expr, k: &Expr) -> Result<String> {
        if k.is_one() {
            return self.write(b, TIGHT);
        }
        if b.is_sym("E") {
            return Ok(format!("{}.exp()", self.on(k)?));
        }
        let on = self.on(b)?;
        if let Num(n) = k {
            if n.is_int() {
                let k = small(n)
                    .and_then(|k| i32::try_from(k).ok())
                    .ok_or_else(|| anyhow!("The exponent is outside the range of Rust powi"))?;
                return Ok(format!("{on}.powi({k})"));
            }
            if *n == RBig::from_parts(1.into(), 2u8.into()) {
                return Ok(format!("{on}.sqrt()"));
            }
            if *n.denominator() == dashu::integer::UBig::from(2u8) && n.numerator() == &3.into() {
                return Ok(format!("{on}.sqrt().powi(3)"));
            }
            if *k == ratio(1, 3) {
                return Ok(format!("{on}.cbrt()"));
            }
        }
        Ok(format!("{on}.powf({})", self.write(k, LOOSE)?))
    }

    fn when(&self, c: &Expr) -> Result<String> {
        let args = c.args();
        let two = |mark: &str| -> Result<String> {
            Ok(format!(
                "{} {mark} {}",
                self.write(&args[0], SUM)?,
                self.write(&args[1], SUM)?
            ))
        };
        match c.head() {
            _ if c.is_sym("True") => Ok("true".into()),
            _ if c.is_sym("False") => Ok("false".into()),
            "Less" => two("<"),
            "LessEqual" => two("<="),
            "Equal" => two("=="),
            "Unequal" => two("!="),
            "And" | "Or" => {
                let mut parts = vec![];
                for a in args {
                    parts.push(format!("({})", self.when(a)?));
                }
                Ok(parts.join(if c.is("And") { " && " } else { " || " }))
            }
            "Not" => Ok(format!("!({})", self.when(&args[0])?)),
            _ => bail!("No Rust for the condition {c}"),
        }
    }
}

// A Rust function, and a test that holds it to answers worked out to 40 digits
pub fn write(m: &Machine, args: &[Expr]) -> Result<String> {
    let job = read(args, true)?;
    let Table { rows, remarks } = table(m, &job)?;
    let w = Writer { ty: job.ty() };
    let (ty, name, count) = (w.ty, &job.name, job.outputs.len());
    let sums = taken_sums(&job.outputs);
    let outputs: Vec<Expr> = job.outputs.iter().map(|o| line_up(o, &sums, ty)).collect();
    let (shared, out) = share(&outputs);
    let mut body = vec![];
    for (part, e) in &shared {
        body.push(format!("let {part} = {};", w.typed(e, LOOSE)?));
    }
    let mut results = vec![];
    for e in &out {
        results.push(w.write(e, LOOSE)?);
    }
    body.push(if job.many {
        format!("[{}]", results.join(", "))
    } else {
        results.pop().unwrap()
    });
    let array = |all: &[f64]| {
        let all: Vec<String> = all.iter().map(|x| w.number(*x)).collect();
        format!("[{}]", all.join(", "))
    };
    // A result that passes close to 0 is judged by its usual size
    let mut usual = vec![];
    for k in 0..count {
        let mut all: Vec<f64> = rows.iter().map(|r| r.want[k].abs()).collect();
        all.sort_by(f64::total_cmp);
        usual.push(all[all.len() / 2]);
    }
    let allowed = if job.single { 1e-5 } else { 1e-12 };
    if job.outputs.iter().any(|o| o.has_head(&["Piecewise"])) {
        let names: Vec<_> = job.inputs.iter().map(|i| i.name.clone()).collect();
        let range: Vec<_> = job.inputs.iter().map(|i| i.bounds).collect();
        let span = Span {
            names: &names,
            range: &range,
            ty,
            sums: &sums,
        };
        for (k, o) in job.outputs.iter().enumerate() {
            if o.has_head(&["Piecewise"]) && gaps(o).is_some() {
                span.check_choices(
                    o,
                    rows.iter().map(|row| {
                        let want = round(row.want[k], ty);
                        let bound =
                            round(round(allowed, ty) * want.abs().max(round(usual[k], ty)), ty);
                        (row.at.as_slice(), want, bound)
                    }),
                )?;
            }
        }
    }
    let params: Vec<String> = job
        .inputs
        .iter()
        .map(|i| {
            let used = job.outputs.iter().any(|e| e.has(&Sym(i.name.clone())));
            let prefix = if used { "" } else { "_" };
            format!("{prefix}{}: {ty}", i.name)
        })
        .collect();
    let given: Vec<String> = (0..job.inputs.len()).map(|i| format!("at[{i}]")).collect();
    let ranges: Vec<String> = job
        .inputs
        .iter()
        .map(|i| format!("{} {} to {}", i.name, plain(i.lo), plain(i.hi)))
        .collect();
    let call = format!("super::{name}({})", given.join(", "));
    let result = if job.many {
        format!("[{ty}; {count}]")
    } else {
        ty.into()
    };
    let mut lines = String::new();
    for r in &rows {
        lines += &format!("            ({}, {}),\n", array(&r.at), array(&r.want));
    }
    let mut checked = String::from("// Checked for ");
    checked += &if ranges.is_empty() {
        "no inputs".into()
    } else {
        ranges.join(", ")
    };
    for r in remarks {
        checked += &format!("\n// {r}");
    }
    Ok(format!(
        "{checked}\npub fn {name}({params}) -> {result} {{\n    {body}\n}}\n
#[cfg(test)]
mod {name}_derivation {{
    // Reference values are evaluated to 40 digits and rounded to {ty}.
    #[test]
    fn matches_the_derivation() {{
        let usual: [{ty}; {count}] = {usual};
        let cases: [([{ty}; {inputs}], [{ty}; {count}]); {rows}] = [
{lines}        ];
        for (at, want) in cases {{
            let got = {got};
            for ((got, want), usual) in got.into_iter().zip(want).zip(usual) {{
                let allowed = {allowed:e} * want.abs().max(usual);
                assert!((got - want).abs() <= allowed, \"{{at:?}} gave {{got}}, expected {{want}}\");
            }}
        }}
    }}
}}",
        params = params.join(", "),
        body = body.join("\n    "),
        usual = array(&usual),
        inputs = job.inputs.len(),
        rows = rows.len(),
        got = if job.many { call } else { format!("[{call}]") },
    ))
}

// The same table for a test in another language
pub fn samples(m: &mut Machine, args: &[Expr]) -> Result<Expr> {
    let job = read(args, false)?;
    let mut out = vec![];
    let Table { rows, remarks } = table(m, &job)?;
    for r in rows {
        let row = |all: Vec<f64>| {
            list(
                all.into_iter()
                    .map(|x| Sym(format!("{x:?}").as_str().into()))
                    .collect(),
            )
        };
        out.push(list(vec![row(r.at), row(r.want)]));
    }
    for r in remarks {
        m.say(format!("Samples: {r}."));
    }
    m.say(
        "Samples: each reference value is evaluated at the displayed input and rounded to f64."
            .into(),
    );
    Ok(list(out))
}
