use super::{
    eval::stepped,
    expr::{
        Call, Expr, Num, Sym, add, call, exp, expand, gcd, int, mul, pow, ratio, raw, sqrt, sym,
    },
    real::{is_neg, is_zero, settled},
    simplify::{Facts, simplify, tidy},
};
use dashu::rational::RBig;
use std::cell::Cell;

pub fn diff(e: &Expr, x: &Expr) -> Expr {
    if e == x {
        return int(1);
    }
    let Call(head, args) = e else {
        return int(0);
    };
    if !e.has(x) {
        return int(0);
    }
    let a = &args[0];
    let one = |h: &str| call(h, vec![a.clone()]);
    let outer = match &**head {
        "Plus" => return add(args.iter().map(|a| diff(a, x)).collect()),
        "List" => return raw("List", args.iter().map(|a| diff(a, x)).collect()),
        "Times" => {
            let mut out = vec![];
            for i in 0..args.len() {
                let d = diff(&args[i], x);
                if !d.is_zero() {
                    let mut parts = args.clone();
                    parts[i] = d;
                    out.push(mul(parts));
                }
            }
            return add(out);
        }
        "Power" => {
            let e2 = &args[1];
            if !e2.has(x) {
                return e2 * pow(a.clone(), e2 - int(1)) * diff(a, x);
            }
            let grow = diff(&(e2 * one("Log")), x);
            return e * grow;
        }
        "Derivative" if args.len() == 3 => {
            return raw(
                "Derivative",
                vec![&args[0] + int(1), args[1].clone(), args[2].clone()],
            ) * diff(&args[2], x);
        }
        "ArcTan" if args.len() == 2 => {
            let (u, v) = (&args[0], &args[1]);
            return (u * diff(v, x) - v * diff(u, x))
                / (pow(u.clone(), int(2)) + pow(v.clone(), int(2)));
        }
        "Max" | "Min" => {
            // Each part counts where it is the one that wins
            let mut cases = vec![];
            for (i, a) in args.iter().enumerate().take(args.len() - 1) {
                let mut wins = vec![];
                for b in args.iter().skip(i + 1) {
                    wins.push(if &**head == "Max" {
                        raw("LessEqual", vec![b.clone(), a.clone()])
                    } else {
                        raw("LessEqual", vec![a.clone(), b.clone()])
                    });
                }
                for b in args.iter().take(i) {
                    wins.push(if &**head == "Max" {
                        raw("LessEqual", vec![b.clone(), a.clone()])
                    } else {
                        raw("LessEqual", vec![a.clone(), b.clone()])
                    });
                }
                let when = if wins.len() == 1 {
                    wins.pop().unwrap()
                } else {
                    raw("And", wins)
                };
                cases.push(raw("List", vec![diff(a, x), when]));
            }
            return raw(
                "Piecewise",
                vec![raw("List", cases), diff(&args[args.len() - 1], x)],
            );
        }
        "Piecewise" => {
            let mut cases = vec![];
            for c in a.args() {
                cases.push(raw(
                    "List",
                    vec![diff(&c.args()[0], x), c.args()[1].clone()],
                ));
            }
            let rest = args.get(1).map_or(int(0), |r| diff(r, x));
            return raw("Piecewise", vec![raw("List", cases), rest]);
        }
        "Sin" => one("Cos"),
        "Cos" => -one("Sin"),
        "Tan" => int(1) + pow(one("Tan"), int(2)),
        "ArcSin" => int(1) / sqrt(int(1) - pow(a.clone(), int(2))),
        "ArcCos" => int(-1) / sqrt(int(1) - pow(a.clone(), int(2))),
        "ArcTan" => int(1) / (int(1) + pow(a.clone(), int(2))),
        "Sinh" => one("Cosh"),
        "Cosh" => one("Sinh"),
        "Tanh" => int(1) - pow(one("Tanh"), int(2)),
        "ArcSinh" => int(1) / sqrt(int(1) + pow(a.clone(), int(2))),
        "ArcCosh" => int(1) / sqrt(pow(a.clone(), int(2)) - int(1)),
        "ArcTanh" => int(1) / (int(1) - pow(a.clone(), int(2))),
        "Log" => int(1) / a,
        "Abs" => one("Sign"),
        "Sign" | "Floor" | "Ceiling" | "Round" | "UnitStep" | "HeavisideTheta" => int(0),
        "Erf" => int(2) / sqrt(sym("Pi")) * exp(-pow(a.clone(), int(2))),
        _ if args.len() == 1 => raw("Derivative", vec![int(1), Sym(head.clone()), a.clone()]),
        _ => return raw("D", vec![e.clone(), x.clone()]),
    };
    outer * diff(a, x)
}

// c[0] x^low + c[1] x^(low + 1) + ... near x = 0, from the right.
// Nothing is known past the last one. With no c at all, only that it is no larger than x^low
#[derive(Clone, Debug)]
pub struct Series {
    pub low: i64,
    pub c: Vec<Expr>,
}

// The low of a series that is exactly 0
const NEVER: i64 = 100_000;

struct Near<'a> {
    x: &'a Expr,
    count: usize,
    facts: &'a Facts,
    // More terms could help
    short: Cell<bool>,
}

// A slope says nothing about a jump, so Floor[x] has slope 0 and still climbs
pub fn jumps(e: &Expr, x: &Expr) -> bool {
    let steps = [
        "Sign",
        "Floor",
        "Ceiling",
        "Round",
        "UnitStep",
        "HeavisideTheta",
        "Mod",
        "Piecewise",
        "If",
    ];
    steps.contains(&e.head()) && e.has(x) || e.args().iter().any(|a| jumps(a, x))
}

// The slope of e, if e is a straight line in x
pub fn line(e: &Expr, x: &Expr) -> Option<Expr> {
    let slope = diff(e, x);
    (!slope.has(x) && !jumps(e, x)).then_some(slope)
}

// Asks for more and more terms until good says there are enough
pub fn series(
    e: &Expr,
    x: &Expr,
    counts: &[usize],
    facts: &Facts,
    good: &dyn Fn(&Series) -> bool,
) -> Option<Series> {
    for count in counts {
        let near = Near {
            x,
            count: *count,
            facts,
            short: Cell::new(false),
        };
        match near.of(e).and_then(|s| near.trim(s)) {
            Some(s) if good(&s) => return Some(s),
            None if !near.short.get() => return None,
            _ => {}
        }
    }
    None
}

impl Near<'_> {
    fn zero(&self) -> Series {
        Series {
            low: NEVER,
            c: vec![],
        }
    }

    // Every known term is gone, and more terms could tell what is left
    fn too_short<T>(&self) -> Option<T> {
        self.short.set(true);
        None
    }

    fn plain(&self, e: Expr) -> Series {
        let mut c = vec![int(0); self.count];
        c[0] = e;
        Series { low: 0, c }
    }

    // Drop leading zeros so the first coefficient decides
    fn trim(&self, mut s: Series) -> Option<Series> {
        while let Some(first) = s.c.first() {
            let t = tidy(first, self.facts);
            if t.undefined() {
                return None;
            }
            let gone = t.is_zero()
                || t.letters().is_empty()
                    && settled(&t, &Default::default(), 40).is_some_and(|v| is_zero(&v));
            if !gone {
                s.c[0] = t;
                break;
            }
            s.c.remove(0);
            s.low += 1;
        }
        Some(s)
    }

    fn plus(&self, a: &Series, b: &Series) -> Series {
        let low = a.low.min(b.low);
        let end = (a.low + a.c.len() as i64).min(b.low + b.c.len() as i64);
        let mut c = vec![];
        for k in low..end {
            let pick = |s: &Series| {
                usize::try_from(k - s.low)
                    .ok()
                    .and_then(|i| s.c.get(i).cloned())
                    .unwrap_or(int(0))
            };
            c.push(pick(a) + pick(b));
        }
        Series {
            low: if c.is_empty() { end } else { low },
            c,
        }
    }

    fn times(&self, a: &Series, b: &Series) -> Series {
        let n = a.c.len().min(b.c.len());
        let mut c = vec![];
        for k in 0..n {
            c.push(expand(&add((0..=k)
                .map(|i| &a.c[i] * &b.c[k - i])
                .collect())));
        }
        Series {
            low: a.low + b.low,
            c,
        }
    }

    // outer(u) with u small, from the outer function's own coefficients
    fn inside(&self, outer: &[Expr], u: &Series) -> Series {
        let mut out = self.plain(int(0));
        for c in outer.iter().rev() {
            out = self.plus(&self.times(&out, u), &self.plain(c.clone()));
        }
        out
    }

    // The value at 0, and what is left next to it
    fn small_part(&self, s: &Series) -> Option<(Expr, Series)> {
        if s.low > 0 {
            return Some((int(0), s.clone()));
        }
        if s.c.is_empty() {
            return self.too_short();
        }
        let mut rest = s.clone();
        let first = rest.c[0].clone();
        rest.c[0] = int(0);
        Some((first, rest))
    }

    fn of(&self, e: &Expr) -> Option<Series> {
        if !e.has(self.x) {
            return Some(self.plain(e.clone()));
        }
        if e == self.x {
            let mut s = self.plain(int(1));
            s.low = 1;
            return Some(s);
        }
        let Call(head, args) = e else { return None };
        match &**head {
            "Plus" => {
                let mut out = self.zero();
                for a in args {
                    out = self.plus(&out, &self.of(a)?);
                }
                self.trim(out)
            }
            "Times" => {
                let mut out = self.plain(int(1));
                for a in args {
                    out = self.times(&out, &self.of(a)?);
                }
                self.trim(out)
            }
            "Power" => {
                if args[1].has(self.x) || args[0].is_sym("E") {
                    let power = if args[0].is_sym("E") {
                        args[1].clone()
                    } else {
                        &args[1] * call("Log", vec![args[0].clone()])
                    };
                    let u = self.trim(self.of(&power)?)?;
                    if u.low < 0 && !u.c.is_empty() {
                        // Shrinks faster than any power of x, or grows faster
                        return self.facts.is_negative(&u.c[0]).then(|| self.zero());
                    }
                    let (first, rest) = self.small_part(&u)?;
                    if first.has(self.x) {
                        // x^k hides in E^(k Log[x])
                        return None;
                    }
                    let mut outer = vec![];
                    let mut f = int(1);
                    for k in 0..self.count {
                        if k > 0 {
                            f = f / int(k as i64);
                        }
                        outer.push(f.clone());
                    }
                    let out = self.inside(&outer, &rest);
                    return Some(self.times(&out, &self.plain(exp(first))));
                }
                let b = self.trim(self.of(&args[0])?)?;
                let k = &args[1];
                if b.c.is_empty() {
                    let up = self.facts.is_positive(k);
                    return match k.whole() {
                        _ if b.low > NEVER / 2 => up.then(|| self.zero()),
                        Some(k) if k > 0 => Some(Series {
                            low: b.low * k,
                            c: vec![],
                        }),
                        _ => self.too_short(),
                    };
                }
                let low = (int(b.low) * k).whole()?;
                let lead = b.c[0].clone();
                let mut rest = Series {
                    low: 0,
                    c: b.c.iter().map(|c| c / &lead).collect(),
                };
                rest.c[0] = int(0);
                let mut outer = vec![int(1)];
                for j in 1..self.count {
                    let next = &outer[j - 1] * (k - int(j as i64 - 1)) / int(j as i64);
                    outer.push(next);
                }
                let mut out = self.inside(&outer, &rest);
                out = self.times(&out, &self.plain(pow(lead, k.clone())));
                out.low += low;
                Some(out)
            }
            "Log" => {
                let b = self.trim(self.of(&args[0])?)?;
                if b.c.is_empty() {
                    return if b.low > NEVER / 2 {
                        None
                    } else {
                        self.too_short()
                    };
                }
                let lead = b.c[0].clone();
                let mut rest = Series {
                    low: 0,
                    c: b.c.iter().map(|c| c / &lead).collect(),
                };
                rest.c[0] = int(0);
                let mut outer = vec![int(0)];
                for j in 1..self.count as i64 {
                    outer.push(ratio(if j % 2 == 1 { 1 } else { -1 }, j));
                }
                let mut out = self.inside(&outer, &rest);
                let front = call("Log", vec![lead]) + int(b.low) * raw("Log", vec![self.x.clone()]);
                out = self.plus(&out, &self.plain(front));
                Some(out)
            }
            "Floor" | "Ceiling" | "Round" | "Sign" | "UnitStep" | "HeavisideTheta"
                if args.len() == 1 =>
            {
                Some(self.plain(self.step(head, &args[0])?))
            }
            "Mod" => {
                let (a, b) = (&args[0], &args[1]);
                self.of(&(a - b * call("Floor", vec![a / b])))
            }
            "Max" | "Min" => {
                let mut best = &args[0];
                for a in &args[1..] {
                    let s = self.side(&(a - best))?;
                    if (s > 0) == (&**head == "Max") && s != 0 {
                        best = a;
                    }
                }
                self.of(best)
            }
            "Piecewise" => {
                for pair in args[0].args() {
                    if self.happens(&pair.args()[1])? {
                        return self.of(&pair.args()[0]);
                    }
                }
                self.of(args.get(1).unwrap_or(&int(0)))
            }
            "Abs" => {
                let u = self.trim(self.of(&args[0])?)?;
                if u.c.is_empty() {
                    return Some(u);
                }
                let sign = match self.facts.sign(&u.c[0]) {
                    (0.., _) => int(1),
                    (_, ..=0) => int(-1),
                    _ => return None,
                };
                Some(self.times(&u, &self.plain(sign)))
            }
            "ArcTan" if args.len() == 1 => {
                let u = self.trim(self.of(&args[0])?)?;
                if u.low < 0 && !u.c.is_empty() {
                    let half = sym("Pi") / int(2);
                    let side = match self.facts.sign(&u.c[0]) {
                        (1, _) => half,
                        (_, -1) => -half,
                        _ => return None,
                    };
                    let flipped = self.of(&call("ArcTan", vec![int(1) / &args[0]]))?;
                    let minus = self.times(&flipped, &self.plain(int(-1)));
                    return Some(self.plus(&minus, &self.plain(side)));
                }
                self.taylor(head, &u)
            }
            _ if args.len() == 1 => {
                let u = self.trim(self.of(&args[0])?)?;
                if u.low < 0 && !u.c.is_empty() {
                    if !matches!(&**head, "Erf" | "Tanh") {
                        return None;
                    }
                    return match self.facts.sign(&u.c[0]) {
                        (1, _) => Some(self.plain(int(1))),
                        (_, -1) => Some(self.plain(int(-1))),
                        _ => None,
                    };
                }
                self.taylor(head, &u)
            }
            _ => None,
        }
    }

    // The sign of e right next to 0
    fn side(&self, e: &Expr) -> Option<i64> {
        let s = self.trim(self.of(e)?)?;
        if s.c.is_empty() && s.low < NEVER / 2 {
            return self.too_short();
        }
        // E^(-1/x) has no terms at all, but it is above 0
        match self.facts.sign(s.c.first().unwrap_or(e)) {
            (1, _) => Some(1),
            (_, -1) => Some(-1),
            (0, 0) => Some(0),
            _ => None,
        }
    }

    // The value a step function keeps right next to 0
    fn step(&self, head: &str, e: &Expr) -> Option<Expr> {
        match head {
            "Sign" => return Some(int(self.side(e)?)),
            "UnitStep" | "HeavisideTheta" => return Some(int(i64::from(self.side(e)? >= 0))),
            "Ceiling" => return Some(-self.step("Floor", &-e)?),
            "Round" => return self.step("Floor", &(e + ratio(1, 2))),
            _ => {}
        }
        let u = self.trim(self.of(e)?)?;
        if u.low < 0 && !u.c.is_empty() {
            return None;
        }
        let (first, _) = self.small_part(&u)?;
        if first.whole().is_none() {
            return match first.num() {
                Some(_) => Some(call("Floor", vec![first])),
                None => stepped("Floor", &first),
            };
        }
        let below = self.side(&(e - &first))? < 0;
        Some(first - int(i64::from(below)))
    }

    // Does a condition hold right next to 0?
    fn happens(&self, c: &Expr) -> Option<bool> {
        let args = c.args();
        Some(match c.head() {
            "And" | "Or" => {
                let all = c.is("And");
                for a in args {
                    if self.happens(a)? != all {
                        return Some(!all);
                    }
                }
                all
            }
            "Not" => !self.happens(&args[0])?,
            "Less" => self.side(&(&args[1] - &args[0]))? > 0,
            "LessEqual" => self.side(&(&args[1] - &args[0]))? >= 0,
            "Equal" => self.side(&(&args[1] - &args[0]))? == 0,
            "Unequal" => self.side(&(&args[1] - &args[0]))? != 0,
            _ if c.is_sym("True") => true,
            _ if c.is_sym("False") => false,
            _ => return None,
        })
    }

    fn taylor(&self, head: &str, u: &Series) -> Option<Series> {
        let (first, rest) = self.small_part(u)?;
        if first.has(self.x) {
            return None;
        }
        let y = sym("y$");
        let mut f = raw(head, vec![y.clone()]);
        let mut outer = vec![];
        let mut fact = int(1);
        for k in 0..self.count {
            if k > 0 {
                f = diff(&f, &y);
                fact = fact / int(k as i64);
            }
            if f.has_head(&["Derivative", "D"]) {
                return None;
            }
            let v = f.swap(&y, &first);
            if v.undefined() {
                return None;
            }
            outer.push(v * &fact);
        }
        Some(self.inside(&outer, &rest))
    }
}

// The limit as x goes to a point. up means from above. None means not found
pub fn limit(e: &Expr, x: &Expr, to: &Expr, up: bool, facts: &Facts) -> Option<Expr> {
    // E^u grows too fast for a series, but where u goes says it all
    if e.is("Power")
        && e.args()[0].is_sym("E")
        && let Some(power) = limit(&e.args()[1], x, to, up, facts)
        && power.infinite()
    {
        return Some(if power.leading_minus() { int(0) } else { power });
    }
    let h = sym("h$");
    let facts = facts.with(&raw("Less", vec![int(0), h.clone()]));
    // Sqrt[x] has no plain series in x, but it is h when x is h^2. A root inside a root needs that twice
    let root = root_below(e, x);
    let mut s = None;
    for k in [1, root, root * root] {
        let step = pow(h.clone(), int(k));
        let place = if to.infinite() {
            let far = int(1) / step;
            if to.leading_minus() { -far } else { far }
        } else if up {
            to + step
        } else {
            to - step
        };
        s = series(&e.swap(x, &place), &h, &[4, 8, 14, 22], &facts, &|s| {
            !s.c.is_empty() || s.low > 0
        });
        if s.is_some() || root == 1 {
            break;
        }
    }
    let Some(s) = s else {
        return by_growth(e, x, to, up, &facts);
    };
    if s.low > 0 {
        return Some(int(0));
    }
    let lead = &s.c[0];
    if lead.has(&h) {
        // c Log[h] with h going to 0
        let log = raw("Log", vec![h.clone()]);
        let slope = tidy(&diff(&lead.swap(&log, &sym("l$")), &sym("l$")), &facts);
        return match facts.sign(&slope) {
            (1, _) => Some(-sym("Infinity")),
            (_, -1) => Some(sym("Infinity")),
            _ => None,
        };
    }
    if s.low == 0 {
        return Some(lead.clone());
    }
    match facts.sign(lead) {
        (1, _) => Some(sym("Infinity")),
        (_, -1) => Some(-sym("Infinity")),
        _ => None,
    }
}

// E^u leaves every power and every log behind, so a series cannot compare them. Their logs can.
// Each round takes off one level of exponentials, so this ends
fn by_growth(e: &Expr, x: &Expr, to: &Expr, up: bool, facts: &Facts) -> Option<Expr> {
    fn grows(e: &Expr, x: &Expr) -> bool {
        let here = match e.head() {
            "Power" => e.args()[1].has(x),
            "Sinh" | "Cosh" => e.has(x),
            _ => false,
        };
        here || e.args().iter().any(|a| grows(a, x))
    }
    // largest() has no rule for anything else and would only ask for this limit again
    let known = ["Plus", "Times", "Power", "Sinh", "Cosh"];
    if !known.contains(&e.head()) || !grows(e, x) {
        return None;
    }
    let g = sym("g$");
    let place = if to.infinite() {
        let far = int(1) / &g;
        if to.leading_minus() { -far } else { far }
    } else if up {
        to + &g
    } else {
        to - &g
    };
    let near = raw("Less", vec![int(0), g.clone()]);
    let close = raw("Less", vec![g.clone(), ratio(1, 1000)]);
    let facts = facts.with(&near).with(&close);
    product_limit(&largest(&e.swap(x, &place), &g, &facts)?, &g, &facts)
}

// One product that e comes ever closer to as g goes to 0. None where the largest terms cancel
fn largest(e: &Expr, g: &Expr, facts: &Facts) -> Option<Expr> {
    let Call(head, args) = e else {
        return Some(e.clone());
    };
    if !e.has(g) {
        return Some(e.clone());
    }
    match &**head {
        "Times" => {
            let all: Option<Vec<Expr>> = args.iter().map(|a| largest(a, g, facts)).collect();
            Some(mul(all?))
        }
        "Power" if args[1].has(g) => Some(e.clone()),
        "Power" => Some(pow(largest(&args[0], g, facts)?, args[1].clone())),
        "Sinh" | "Cosh" => {
            let (up, down) = (exp(args[0].clone()), exp(-&args[0]));
            let both = if &**head == "Cosh" {
                up + down
            } else {
                up - down
            };
            largest(&(both / int(2)), g, facts)
        }
        "Plus" => {
            let all: Option<Vec<Expr>> = args.iter().map(|a| largest(a, g, facts)).collect();
            let all = all?;
            'next: for top in &all {
                let mut sum = int(0);
                for t in &all {
                    match product_limit(&(t / top), g, facts) {
                        Some(share) if !share.infinite() => sum = sum + share,
                        _ => continue 'next,
                    }
                }
                let sum = tidy(&sum, facts);
                return matches!(facts.sign(&sum), (1, 1) | (-1, -1)).then(|| sum * top);
            }
            None
        }
        _ => {
            let v = limit(e, g, &int(0), true, facts)?;
            (!v.infinite() && matches!(facts.sign(&v), (1, 1) | (-1, -1))).then_some(v)
        }
    }
}

// The limit of a product, from the sum of the logs of its parts
fn product_limit(e: &Expr, g: &Expr, facts: &Facts) -> Option<Expr> {
    let mut fixed = int(1);
    let mut logs = int(0);
    for f in e.factors() {
        let (base, power) = f.base_power();
        if !f.has(g) {
            fixed = fixed * f;
        } else if base.is_sym("E") {
            logs = logs + power;
        } else if facts.is_positive(&base) {
            logs = logs + power * raw("Log", vec![base]);
        } else if facts.is_negative(&base)
            && let Some(k) = power.whole()
        {
            if k % 2 != 0 {
                fixed = -fixed;
            }
            logs = logs + power * raw("Log", vec![-base]);
        } else {
            return None;
        }
    }
    let v = limit(&logs, g, &int(0), true, facts)?;
    if !v.infinite() {
        return Some(fixed * exp(v));
    }
    if v.leading_minus() {
        return Some(int(0));
    }
    match facts.sign(&fixed) {
        (1, 1) => Some(sym("Infinity")),
        (-1, -1) => Some(-sym("Infinity")),
        _ => None,
    }
}

// The smallest whole number that clears every root of x, such as 6 for Sqrt[x] + x^(1/3)
fn root_below(e: &Expr, x: &Expr) -> i64 {
    let mut out = 1;
    if e.is("Power")
        && e.args()[0].has(x)
        && let Num(n) = &e.args()[1]
        && let Ok(k) = i64::try_from(n.denominator().clone())
    {
        out = k;
    }
    for a in e.args() {
        let k = root_below(a, x);
        let both = if out % k == 0 { out } else { out * k };
        out = if both <= 12 { both } else { out };
    }
    out
}

// c[k] is the part of e next to x^k. None if e is not a polynomial in x
pub fn poly_in(e: &Expr, x: &Expr) -> Option<Vec<Expr>> {
    let mut out: Vec<Expr> = vec![];
    for t in expand(e).terms() {
        let (free, bound) = t.split_letter(x);
        let k = if bound.is_one() {
            0
        } else {
            let (b, k) = bound.base_power();
            if b != *x {
                return None;
            }
            usize::try_from(k.whole()?).ok()?
        };
        if out.len() <= k {
            out.resize(k + 1, int(0));
        }
        out[k] = &out[k] + free;
    }
    while out.last().is_some_and(|c| c.is_zero()) {
        out.pop();
    }
    Some(out)
}

// c x^n E^(quad x^2 + rate x) times Cos or Sin of (turn x + phase)
#[derive(Clone, Debug)]
pub struct Wave {
    pub c: Expr,
    pub n: u32,
    pub quad: Expr,
    pub rate: Expr,
    pub turn: Option<(bool, Expr, Expr)>,
}

// Splits a sum of such parts. None if anything else is in there
// A letter that only turns inside waves, as in Sin[x], repeats after a full turn. What holds on one turn
// holds everywhere, so this gives -Pi <= x <= Pi for such letters
pub fn one_turn(e: &Expr, facts: &Facts) -> Vec<Expr> {
    let known = facts.condition();
    let mut out = vec![];
    for l in e.letters() {
        let x = Sym(l);
        let mut speeds = vec![];
        if known.iter().any(|c| c.has(&x)) || !turns(e, &x, &mut speeds) {
            continue;
        }
        let mut step = RBig::ZERO;
        for s in &speeds {
            // Two waves that never line up again have no turn in common
            let Num(times) = simplify(&(s / &speeds[0]), facts) else {
                step = RBig::ZERO;
                break;
            };
            step = gcd(&step, &times);
        }
        if step.is_zero() {
            continue;
        }
        let half = simplify(
            &call("Abs", vec![sym("Pi") / (&speeds[0] * Num(step))]),
            facts,
        );
        out.push(raw("LessEqual", vec![-&half, x.clone()]));
        out.push(raw("LessEqual", vec![x, half]));
    }
    out
}

// Is x only found inside waves? Collects how fast each one turns
fn turns(e: &Expr, x: &Expr, speeds: &mut Vec<Expr>) -> bool {
    if !e.has(x) {
        return true;
    }
    if matches!(e.head(), "Sin" | "Cos" | "Tan")
        && let Some(line) = poly_in(&e.args()[0], x)
        && let [_, speed] = &line[..]
        && speed.letters().is_empty()
    {
        speeds.push(speed.clone());
        return true;
    }
    !e.args().is_empty() && e.args().iter().all(|a| turns(a, x, speeds))
}

pub fn waves(e: &Expr, x: &Expr) -> Option<Vec<Wave>> {
    let e = expand(&e.swap_with(&mut |p| {
        let a = p.args().first()?.clone();
        match p.head() {
            "Sinh" => Some((exp(a.clone()) - exp(-a)) / int(2)),
            "Cosh" => Some((exp(a.clone()) + exp(-a)) / int(2)),
            _ => None,
        }
    }));
    let mut out = vec![];
    for t in e.terms() {
        let mut parts = vec![Wave {
            c: int(1),
            n: 0,
            quad: int(0),
            rate: int(0),
            turn: None,
        }];
        for f in t.factors() {
            if !f.has(x) {
                parts.iter_mut().for_each(|p| p.c = &p.c * &f);
                continue;
            }
            let (b, k) = f.base_power();
            if b == *x {
                let k: u32 = k.whole()?.try_into().ok()?;
                parts.iter_mut().for_each(|p| p.n += k);
            } else if !b.has(x) {
                let power = if b.is_sym("E") {
                    k
                } else {
                    k * call("Log", vec![b])
                };
                let mut c = poly_in(&power, x)?;
                if c.len() > 3 {
                    return None;
                }
                c.resize(3, int(0));
                for p in &mut parts {
                    p.c = &p.c * exp(c[0].clone());
                    p.rate = &p.rate + &c[1];
                    p.quad = &p.quad + &c[2];
                }
            } else if b.is("Sin") || b.is("Cos") {
                let k = k.whole().filter(|k| (1..40).contains(k))?;
                let mut c = poly_in(&b.args()[0], x)?;
                if c.len() > 2 {
                    return None;
                }
                c.resize(2, int(0));
                for _ in 0..k {
                    let mut next = vec![];
                    for p in &parts {
                        next.extend(turn_more(p, b.is("Cos"), &c[1], &c[0]));
                    }
                    parts = next;
                }
            } else {
                return None;
            }
        }
        out.extend(parts);
    }
    // Same kind of part, one coefficient
    let mut merged: Vec<Wave> = vec![];
    for p in out {
        if let Some(q) = merged
            .iter_mut()
            .find(|q| q.n == p.n && q.quad == p.quad && q.rate == p.rate && q.turn == p.turn)
        {
            q.c = &q.c + &p.c;
        } else {
            merged.push(p);
        }
    }
    merged.retain(|p| !p.c.is_zero());
    Some(merged)
}

fn turn_more(p: &Wave, cos: bool, b: &Expr, phase: &Expr) -> Vec<Wave> {
    let make = |c: Expr, cos: bool, b: Expr, phase: Expr| {
        let mut w = p.clone();
        if b.is_zero() {
            w.c = &p.c * c * call(if cos { "Cos" } else { "Sin" }, vec![phase]);
            w.turn = None;
            return w;
        }
        let flip = b.leading_minus();
        let (b, phase) = if flip { (-b, -phase) } else { (b, phase) };
        w.c = &p.c * if flip && !cos { -c } else { c };
        w.turn = Some((cos, b, phase));
        w
    };
    let Some((first, b0, p0)) = &p.turn else {
        return vec![make(int(1), cos, b.clone(), phase.clone())];
    };
    let (sum, gap) = ((b0 + b, p0 + phase), (b0 - b, p0 - phase));
    let half = ratio(1, 2);
    match (*first, cos) {
        (true, true) => vec![
            make(half.clone(), true, gap.0, gap.1),
            make(half, true, sum.0, sum.1),
        ],
        (false, false) => vec![
            make(half.clone(), true, gap.0, gap.1),
            make(-half, true, sum.0, sum.1),
        ],
        (false, true) => vec![
            make(half.clone(), false, sum.0, sum.1),
            make(half, false, gap.0, gap.1),
        ],
        (true, false) => vec![
            make(half.clone(), false, sum.0, sum.1),
            make(-half, false, gap.0, gap.1),
        ],
    }
}

pub fn numeric_sign(e: &Expr) -> Option<i32> {
    let v = settled(e, &Default::default(), 30)?;
    Some(if is_zero(&v) {
        0
    } else if is_neg(&v) {
        -1
    } else {
        1
    })
}
