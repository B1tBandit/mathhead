use super::{
    expr::{Call, Expr, Name, Num, Sym, add, call, exp, int, mul, pow, ratio, raw, sqrt, sym},
    poly::Poly,
    real::{Big, Point, Real, is_neg, is_zero, relation, settled, size},
    root,
    simplify::{Facts, simplify},
};
use dashu::{base::Abs, integer::IBig, rational::RBig};
use std::{collections::BTreeSet, f64::consts::LOG10_2};

// How an answer was checked
#[derive(Clone, Debug, PartialEq)]
pub enum Known {
    Proven(&'static str),
    // Worked out by exact rules, then compared with the plain number
    Derived(usize),
    Digits(usize),
    // Fits this many totals exactly
    Totals(usize),
}

impl Known {
    // What can be said about a result that rests on both
    pub fn weaker(self, other: Known) -> Known {
        match (self, other) {
            (Known::Proven(_), k) | (k, Known::Proven(_)) => k,
            (Known::Derived(a), Known::Derived(b)) => Known::Derived(a.min(b)),
            (Known::Digits(a) | Known::Derived(a), Known::Digits(b) | Known::Derived(b)) => {
                Known::Digits(a.min(b))
            }
            (k, _) => k,
        }
    }

    pub fn text(&self) -> String {
        match self {
            Known::Proven(how) => format!("Proven: {how}."),
            Known::Derived(n) => {
                format!("Derived exactly, and it matches the plain number to {n} digits.")
            }
            Known::Digits(n) => {
                format!("Matches to {n} digits. That is strong evidence, not a proof.")
            }
            Known::Totals(n) => {
                format!("Fits the first {n} totals exactly. That is strong evidence, not a proof.")
            }
        }
    }
}

pub fn decimal(v: &Big, digits: usize) -> String {
    if is_zero(v) {
        return "0".into();
    }
    // Round to the digits asked for, then place the point by hand
    let bits = v.precision().max(digits * 4 + 40);
    let real = Real::new(bits + 40);
    let x = v.clone().abs().with_precision(bits + 40).value();
    let mut place = (size(v) as f64 * std::f64::consts::LOG10_2).floor() as isize;
    let ten = |k: isize| real.whole_power(&real.int(10), k as i64).unwrap();
    if ten(place) > x {
        place -= 1;
    }
    let mut whole: IBig = (&x * ten(digits as isize - 1 - place))
        .round()
        .to_int()
        .value();
    if whole.to_string().len() > digits {
        whole /= 10;
        place += 1;
    }
    let text = whole.to_string();
    let sign = if is_neg(v) { "-" } else { "" };
    let body = if (-5..0).contains(&place) {
        format!("0.{}{text}", "0".repeat((-place - 1) as usize))
    } else if place >= 0 && (place as usize) < digits {
        let (a, b) = text.split_at(place as usize + 1);
        format!("{a}.{b}")
    } else {
        let (a, b) = text.split_at(1);
        format!("{a}.{b}*10^{place}")
    };
    format!(
        "{sign}{}",
        if body.contains("*10^") {
            body
        } else {
            trim(&body)
        }
    )
}

fn trim(text: &str) -> String {
    if !text.contains('.') {
        return text.into();
    }
    text.trim_end_matches('0').trim_end_matches('.').into()
}

// Parts of the question that may show up in the answer, such as Log[3] or Sqrt[5]
pub fn hints(all: &[&Expr], skip: &Expr) -> Vec<Expr> {
    let mut out = BTreeSet::new();
    fn walk(e: &Expr, skip: &Expr, out: &mut BTreeSet<Expr>) {
        match e {
            Num(n) => {
                let mut small = true;
                for side in [n.numerator().clone().abs(), n.denominator().clone().into()] {
                    match i64::try_from(side) {
                        Ok(k) if k < 1000 => {
                            if k > 1 {
                                out.insert(call("Log", vec![int(k)]));
                                out.insert(sqrt(int(k)));
                            }
                        }
                        _ => small = false,
                    }
                }
                if !small {
                    out.insert(raw("Log", vec![Num(n.clone().abs())]));
                }
            }
            Call(head, args) => {
                if !e.has(skip) && e.letters().is_empty() && !matches!(&**head, "Plus" | "Times") {
                    out.insert(e.clone());
                }
                if args.len() == 1
                    && e.has(skip)
                    && matches!(&**head, "Sin" | "Cos" | "Tan" | "ArcTan" | "Erf")
                {
                    out.insert(call(head, vec![int(1)]));
                }
                args.iter().for_each(|a| walk(a, skip, out));
            }
            _ => {}
        }
    }
    all.iter().for_each(|e| walk(e, skip, &mut out));
    if all.iter().any(|e| e.has(&sym("E"))) {
        out.insert(sym("E"));
        out.insert(exp(int(-1)));
        out.insert(sqrt(sym("Pi")) * call("Erf", vec![int(1)]));
    }
    out.into_iter().filter(|e| e.num().is_none()).collect()
}

fn fits(row: &[i64], digits: usize, parts: usize) -> bool {
    // The digits a relation uses up by chance must be far fewer than the digits it matches
    let used: f64 = row
        .iter()
        .map(|k| (k.unsigned_abs() as f64 + 1.0).log10())
        .sum();
    row[0] != 0 && used + (parts as f64) * 0.5 + 18.0 < digits as f64
}

fn combine(v: &Big, basis: &[Expr], digits: usize) -> Option<Expr> {
    let mut x = vec![v.clone()];
    for b in basis {
        x.push(settled(b, &Point::new(), digits + 15)?);
    }
    let row = relation(&x, digits - 3, 100_000)?;
    if !fits(&row, digits, basis.len()) {
        return None;
    }
    let mut out = vec![];
    for (k, b) in row[1..].iter().zip(basis) {
        out.push(ratio(-k, row[0]) * b);
    }
    Some(add(out))
}

// An exact form of a number, or None
pub fn closed_form(v: &Big, extra: &[Expr], digits: usize) -> Option<Expr> {
    if is_zero(v) {
        return Some(int(0));
    }
    // 10^-30 Sqrt[2] is found as Sqrt[2]
    let far = size(v).abs();
    if far > 60
        && let Some((unit, near)) = near_one(v)
    {
        return Some(Num(unit) * closed_form(&near, extra, digits)?);
    }
    let pi = sym("Pi");
    let log = |n: i64| call("Log", vec![int(n)]);
    let root = |n: i64| sqrt(int(n));
    if let Some(e) = combine(v, &[int(1)], digits) {
        return Some(e);
    }
    // One constant times a fraction, or the root of one
    let singles = [
        pi.clone(),
        pow(pi.clone(), int(2)),
        sqrt(pi.clone()),
        int(1) / &pi,
        log(2),
        &pi * log(2),
        sym("Catalan"),
        call("Zeta", vec![int(3)]),
        sym("E"),
        sym("EulerGamma"),
        pow(pi.clone(), int(3)),
        pow(pi.clone(), int(4)),
        sqrt(&pi * int(2)),
    ];
    for s in singles.iter().chain(extra) {
        if let Some(e) = combine(v, std::slice::from_ref(s), digits) {
            return Some(e);
        }
    }
    if let Some(e) = algebraic(v, digits) {
        return Some(e);
    }
    let bases: Vec<Vec<Expr>> = vec![
        vec![int(1), pi.clone(), log(2), log(3)],
        vec![int(1), root(2), root(3), root(6)],
        vec![
            pi.clone(),
            &pi * root(2),
            &pi * root(3),
            &pi * log(2),
            int(1),
        ],
        vec![
            int(1),
            pow(pi.clone(), int(2)),
            pow(log(2), int(2)),
            &pi * log(2),
            sym("Catalan"),
            log(2),
            pi.clone(),
        ],
        vec![
            call("Zeta", vec![int(3)]),
            pow(pi.clone(), int(2)) * log(2),
            pow(log(2), int(3)),
            pow(pi.clone(), int(3)),
            &pi * sym("Catalan"),
            pow(pi.clone(), int(2)),
            int(1),
        ],
        vec![int(1), sym("E"), exp(int(-1)), pow(sym("E"), int(2))],
        vec![
            int(1),
            sym("EulerGamma"),
            log(2),
            call("Log", vec![pi.clone()]),
        ],
    ];
    for b in bases {
        if let Some(e) = combine(v, &b, digits) {
            return Some(e);
        }
    }
    if !extra.is_empty() {
        let mut b = vec![int(1), pi.clone()];
        b.extend(extra.iter().take(7).cloned());
        if let Some(e) = combine(v, &independent(b, digits), digits) {
            return Some(e);
        }
        let mut b = vec![int(1), pi.clone()];
        b.extend(extra.iter().take(6).map(|e| e * &pi));
        if let Some(e) = combine(v, &independent(b, digits), digits) {
            return Some(e);
        }
    }
    // A product of powers, such as 3^(1/4) Sqrt[Pi]
    if is_neg(v) {
        return None;
    }
    let mut real = Real::new(digits * 10 / 3 + 60);
    let l = real.ln(&v.clone().with_precision(real.bits).value())?;
    let atoms = [int(2), int(3), int(5), pi, sym("E")];
    let mut x = vec![l];
    for a in &atoms {
        x.push(settled(
            &call("Log", vec![a.clone()]),
            &Point::new(),
            digits + 15,
        )?);
    }
    let row = relation(&x, digits - 3, 200)?;
    if !fits(&row, digits, 5) {
        return None;
    }
    let parts = row[1..]
        .iter()
        .zip(&atoms)
        .map(|(k, a)| pow(a.clone(), ratio(-k, row[0])));
    Some(mul(parts.collect()))
}

// Drop anything already made from the ones before it
fn independent(all: Vec<Expr>, digits: usize) -> Vec<Expr> {
    let mut out: Vec<Expr> = vec![];
    for e in all {
        let Some(v) = settled(&e, &Point::new(), digits + 15) else {
            continue;
        };
        if out.contains(&e) || !out.is_empty() && combine(&v, &out, digits).is_some() {
            continue;
        }
        out.push(e);
    }
    out
}

// A root of a small whole polynomial, as long as it opens into plain roots
pub fn algebraic(v: &Big, digits: usize) -> Option<Expr> {
    let bits = digits * 10 / 3 + 60;
    let real = Real::new(bits);
    let x = v.clone().with_precision(bits).value();
    let mut powers = vec![real.int(1)];
    for k in 1..=6 {
        powers.push(&powers[k - 1] * &x);
    }
    for (n, step) in [
        (2usize, 1usize),
        (2, 2),
        (3, 1),
        (4, 1),
        (2, 3),
        (1, 3),
        (1, 4),
        (1, 5),
        (1, 6),
    ] {
        if n * step > 6 {
            continue;
        }
        let row: Vec<Big> = (0..=n).map(|k| powers[k * step].clone()).collect();
        let Some(r) = relation(&row, digits - 3, 1_000_000) else {
            continue;
        };
        let used: f64 = r
            .iter()
            .map(|k| (k.unsigned_abs() as f64 + 1.0).log10())
            .sum();
        if used + 18.0 > digits as f64 {
            continue;
        }
        if n == 1 {
            let inside = Num(RBig::from_parts_signed((-r[0]).into(), r[1].into()));
            return pick(
                vec![
                    pow(inside.clone(), ratio(1, step as i64)),
                    -pow(-inside, ratio(1, step as i64)),
                ],
                v,
            );
        }
        if n == 2 {
            let (c, b, a) = (int(r[0]), int(r[1]), int(r[2]));
            let spread = &b * &b - int(4) * &a * &c;
            let mut all = vec![];
            for sign in [1, -1] {
                let y = simplify(
                    &((int(sign) * sqrt(spread.clone()) - &b) / (int(2) * &a)),
                    &Facts::default(),
                );
                if step == 1 {
                    all.push(y);
                } else {
                    all.push(pow(y.clone(), ratio(1, step as i64)));
                    all.push(-pow(y, ratio(1, step as i64)));
                }
            }
            return pick(all, v);
        }
        // Higher ones are named by their polynomial
        let c: Vec<Poly> = r.iter().map(|c| Poly::num(RBig::from(*c))).collect();
        return pick(root::named(&Poly::from_coeffs(0, &c), 0)?, v);
    }
    None
}

// A number as a power of ten times one between 1 and 10, or a little outside
fn near_one(v: &Big) -> Option<(RBig, Big)> {
    let k = (size(v) as f64 * LOG10_2).floor() as i64;
    if k.abs() > 100_000 {
        return None;
    }
    let unit = ten(k);
    let near = v / Real::new(v.precision().max(200)).num(&unit);
    Some((unit, near))
}

// 10^k
pub fn ten(k: i64) -> RBig {
    let big = dashu::integer::UBig::from(10u32).pow(k.unsigned_abs() as usize);
    if k < 0 {
        RBig::from_parts(1.into(), big)
    } else {
        big.into()
    }
}

fn pick(all: Vec<Expr>, v: &Big) -> Option<Expr> {
    all.into_iter()
        .find(|e| settled(e, &Point::new(), 50).is_some_and(|w| size(&(&w - v)) < size(v) - 140))
}

// Try formulas in the letters against the value at made-up numbers, then test the winner on fresh ones
pub fn with_letters(
    letters: &BTreeSet<Name>,
    facts: &Facts,
    value: &mut dyn FnMut(&Point) -> Option<Big>,
) -> Option<Expr> {
    if letters.len() > 2 {
        return None;
    }
    let l: Vec<Expr> = letters.iter().map(|s| Sym(s.clone())).collect();
    let pi = sym("Pi");
    let mut atoms = vec![];
    let f = |h: &str, e: Expr| call(h, vec![e]);
    for a in &l {
        atoms.extend([
            a.clone(),
            int(1) / a,
            pow(a.clone(), int(2)),
            sqrt(a.clone()),
            int(1) / sqrt(a.clone()),
            f("Log", a.clone()),
            exp(-a),
            f("ArcTan", a.clone()),
        ]);
    }
    if let [a, b] = &l[..] {
        let (p, q) = (pow(a.clone(), int(2)), pow(b.clone(), int(2)));
        atoms.extend([
            a * b,
            a / b,
            b / a,
            f("ArcTan", a / b),
            f("ArcTan", b / a),
            f("Log", &p + &q),
            int(1) / (&p + &q),
            a / (&p + &q),
            b / (&p + &q),
            int(1) / (a + b),
            f("Log", a + b),
            sqrt(&p + &q),
            exp(-(a * b)),
        ]);
    }
    let mut tests = vec![];
    for seed in 11..14 {
        // Numbers with nothing special about them, so no two formulas meet by accident
        let mut at = facts.sample(letters, seed)?;
        for (k, v) in at.iter_mut() {
            let mut real = Real::new(400);
            let twist = real.exp(&(v.clone() / real.int(7)))? / real.int(1000);
            let moved = v.clone() + twist;
            *v = moved;
            let _ = k;
        }
        let good = facts
            .condition()
            .iter()
            .all(|c| Real::new(400).holds(c, &at) == Some(true));
        if !good {
            return None;
        }
        let v = value(&at)?;
        tests.push((at, v));
    }
    let works = |e: &Expr| {
        tests.iter().all(|(at, v)| {
            settled(e, at, 50).is_some_and(|w| &w == v || size(&(&w - v)) < size(v) - 130)
        })
    };
    let fronts = [int(1), pi.clone(), sqrt(pi)];
    let (at, v) = &tests[0];
    let mut groups: Vec<Vec<Expr>> = vec![];
    for front in &fronts {
        for a in &atoms {
            groups.push(vec![front * a]);
        }
        groups.push(
            [int(1)]
                .iter()
                .chain(atoms.iter().take(8))
                .map(|a| front * a)
                .collect(),
        );
        for part in atoms.chunks(6) {
            groups.push([int(1)].iter().chain(part).map(|a| front * a).collect());
        }
    }
    for g in groups {
        let mut x = vec![v.clone()];
        for e in &g {
            match settled(e, at, 58) {
                Some(w) => x.push(w),
                None => break,
            }
        }
        if x.len() != g.len() + 1 {
            continue;
        }
        let Some(row) = relation(&x, 48, 1000) else {
            continue;
        };
        if !fits(&row, 48, g.len()) {
            continue;
        }
        let e = add(row[1..]
            .iter()
            .zip(&g)
            .map(|(k, b)| ratio(-k, row[0]) * b)
            .collect());
        if works(&e) {
            return Some(simplify(&e, facts));
        }
    }
    None
}
