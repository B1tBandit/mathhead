use super::{
    expr::{Expr, Num, Sym, int, ratio, raw},
    gaps::{by_cases, constant_test},
    poly::Poly,
    range::number_range,
    search::cases,
    simplify::{Desk, Facts},
};
use dashu::rational::RBig;
use std::{
    collections::{BTreeMap, BTreeSet},
    time::Instant,
};

// Something that is above 0, or at least 0 when it is not strict
#[derive(Clone)]
struct Line {
    p: Poly,
    strict: bool,
}

// Proves that conditions never hold together. Things above 0 stay there when they are multiplied or added.
// So if a sum of them comes to 0, one of the conditions has to fail.
// This settles claims a search never can: ones without limits, and ones that touch their limit
pub fn clash(conditions: &[Expr], until: Instant) -> bool {
    let Ok(split) = cases(&by_cases(&raw("And", conditions.to_vec()))) else {
        return false;
    };
    split.into_iter().all(|mut case| {
        // Only now is every part one that has to have a value
        case.extend(in_order(&case));
        cases(&raw("And", case)).is_ok_and(|all| all.iter().all(|case| never_holds(case, until)))
    })
}

// A function that only rises keeps the order of what goes in
fn in_order(conditions: &[Expr]) -> Vec<Expr> {
    let mut parts = BTreeSet::new();
    for c in conditions {
        gather(c, &rises, &mut parts);
    }
    let parts: Vec<Expr> = parts.into_iter().collect();
    let mut out = vec![];
    for (i, f) in parts.iter().enumerate() {
        for g in &parts[..i] {
            let (Some((x, a)), Some((y, b))) = (inside(f), inside(g)) else {
                continue;
            };
            if f.head() != g.head() || a != b {
                continue;
            }
            let both = |head: &str, x: &Expr, y: &Expr, f: &Expr, g: &Expr| {
                let one = |x: &Expr, y: &Expr| raw(head, vec![x.clone(), y.clone()]);
                raw("And", vec![one(x, y), one(f, g)])
            };
            out.push(raw(
                "Or",
                vec![
                    both("Less", &x, &y, f, g),
                    both("Equal", &x, &y, f, g),
                    both("Less", &y, &x, g, f),
                ],
            ));
        }
    }
    // Each pair makes three times as many cases
    out.truncate(3);
    out
}

// What goes into a function that only rises, and what has to match for two of them to be the same function
fn inside(part: &Expr) -> Option<(Expr, Expr)> {
    let args = part.args();
    if !part.is("Power") {
        return Some((args[0].clone(), int(0)));
    }
    let (base, k) = (&args[0], &args[1]);
    match (base, k) {
        (Num(n), _) if *n > RBig::ONE => Some((k.clone(), base.clone())),
        _ if base.is_sym("E") => Some((k.clone(), base.clone())),
        // A power such as x^2.2 has no value below 0
        (_, Num(n)) if *n > RBig::ZERO && !n.is_int() => Some((base.clone(), k.clone())),
        _ => None,
    }
}

fn rises(part: &Expr) -> bool {
    match part.head() {
        "Log" | "ArcTan" | "ArcSin" | "Tanh" | "Sinh" | "Erf" | "ArcSinh" | "ArcTanh" => {
            part.args().len() == 1
        }
        "Power" => inside(part).is_some(),
        _ => false,
    }
}

fn never_holds(case: &[Expr], until: Instant) -> bool {
    let mut open = vec![];
    for c in case {
        if !c.letters().is_empty() {
            open.push(c.clone());
        } else if constant_test(c) == Some(false) {
            return true;
        }
    }
    let Some((desk, mut lines)) = above_zero(&open) else {
        return false;
    };
    if adds_to_zero(&lines, until) {
        return true;
    }
    pair_up(&desk, &mut lines);
    adds_to_zero(&lines, until)
}

// What the conditions say, and what is always true of the parts in them
fn above_zero(conditions: &[Expr]) -> Option<(Desk, Vec<Line>)> {
    let mut facts = Facts::default();
    let mut above = vec![];
    let mut parts = BTreeSet::new();
    for c in conditions {
        facts.learn(c);
        gather(c, &has_limits, &mut parts);
        above.push((&c.args()[1] - &c.args()[0], c.is("Less")));
    }
    for part in &parts {
        above.extend(always(part));
    }
    let gaps: Vec<&Expr> = above.iter().map(|a| &a.0).collect();
    // Equal sides become rules here, so they read as 0
    let desk = Desk::new(&gaps, &facts);
    let mut lines = vec![Line {
        p: desk.reduce(&Poly::one()),
        strict: true,
    }];
    for (gap, strict) in above {
        // A branch can put a denominator at 0. Its other conditions can still contradict each other.
        let Some(f) = desk.read(&gap) else {
            continue;
        };
        let p = match facts.sign(&desk.write(&f.bottom)) {
            (1, _) => f.top,
            (_, -1) => f.top.scale(&(-1).into()),
            _ => f.top.mul(&f.bottom),
        };
        for p in [lighter(&p, strict, &desk, &facts), p] {
            let p = desk.reduce(&p);
            if !p.is_zero() || strict {
                lines.push(Line { p, strict });
            }
        }
    }
    for (i, part) in desk.letter_list().iter().enumerate() {
        let p = Poly::letter(i);
        if part.letters().is_empty() {
            // Pi, Sqrt[2] and the like lie between two numbers
            let r = number_range(part).ok()?;
            let (lo, hi) = (RBig::try_from(r.lo).ok()?, RBig::try_from(r.hi).ok()?);
            for p in [p.sub(&Poly::num(lo)), Poly::num(hi).sub(&p)] {
                lines.push(Line { p, strict: false });
            }
        } else if !matches!(part, Sym(_)) {
            let sign = facts.sign(part);
            for (side, p) in [(sign.0, p.clone()), (-sign.1, p.scale(&(-1).into()))] {
                let strict = side > 0;
                if side >= 0 {
                    lines.push(Line { p, strict });
                }
            }
        }
    }
    Some((desk, lines))
}

// Two at a time, along with squares, which are never below 0
fn pair_up(desk: &Desk, lines: &mut Vec<Line>) {
    let first = lines.clone();
    for (i, a) in first.iter().enumerate().skip(1) {
        for b in &first[1..=i] {
            lines.push(Line {
                p: desk.reduce(&a.p.mul(&b.p)),
                strict: a.strict && b.strict,
            });
        }
    }
    let mut squares = vec![];
    let mut each: Vec<Poly> = (0..desk.letter_list().len()).map(Poly::letter).collect();
    each.push(Poly::one());
    for (i, a) in each.iter().enumerate() {
        for b in &each[..i] {
            squares.push(desk.reduce(&a.add(b).pow(2)));
            squares.push(desk.reduce(&a.sub(b).pow(2)));
        }
    }
    let even: BTreeSet<Vec<u16>> = lines
        .iter()
        .flat_map(|l| l.p.0.keys())
        .chain(squares.iter().flat_map(|p| p.0.keys()))
        .filter(|k| k.iter().all(|n| n % 2 == 0))
        .cloned()
        .collect();
    for key in even {
        squares.push(Poly(BTreeMap::from([(key, RBig::ONE)])));
    }
    let strict = false;
    lines.extend(squares.into_iter().map(|p| Line { p, strict }));
}

// Every part of e that is wanted and has a letter in it
fn gather(e: &Expr, wanted: &dyn Fn(&Expr) -> bool, parts: &mut BTreeSet<Expr>) {
    if wanted(e) && !e.letters().is_empty() {
        parts.insert(e.clone());
    }
    e.args().iter().for_each(|a| gather(a, wanted, parts));
}

fn has_limits(part: &Expr) -> bool {
    !always(part).is_empty()
}

// What is always at least 0, or above 0 where marked, whatever goes into this part
fn always(part: &Expr) -> Vec<(Expr, bool)> {
    let half = ratio(1, 2);
    match (part.head(), part.args()) {
        ("Floor", [u]) => vec![(u - part, false), (part - u + int(1), true)],
        ("Ceiling", [u]) => vec![(part - u, false), (u - part + int(1), true)],
        ("Round", [u]) => vec![(u - part + &half, false), (part - u + half, false)],
        // The rest has the sign of what it is divided by
        ("Mod", [_, m]) => vec![(part * m, false), (m * m - part * m, true)],
        ("Sin" | "Cos" | "Erf", [_]) => vec![(int(1) - part, false), (part + int(1), false)],
        _ => vec![],
    }
}

// a b > 0 says that a > 0 when b is known to be above 0
fn lighter(p: &Poly, strict: bool, desk: &Desk, facts: &Facts) -> Poly {
    let (n, parts) = p.factor();
    if parts.len() == 1 && parts[0].1 == 1 {
        return p.clone();
    }
    let mut out = Poly::num(n);
    for (f, k) in parts {
        let sign = facts.sign(&desk.write(&f));
        let k = if strict || sign.0 > 0 || sign.1 < 0 {
            k % 2
        } else {
            k
        };
        // A factor that may be 0 only says something about the rest when the whole is above 0
        let least = if strict { 0 } else { 1 };
        if k == 1 && sign.0 >= least {
            continue;
        }
        if k == 1 && sign.1 <= -least {
            out = out.scale(&(-1).into());
            continue;
        }
        out = out.mul(&f.pow(k));
    }
    out
}

// Is there a sum of these, each counted any number of times, that comes to 0 with something above 0 in it?
fn adds_to_zero(lines: &[Line], until: Instant) -> bool {
    // A term that has the same sign everywhere can't go away again, so the lines with it are no use
    let mut used: Vec<&Line> = lines.iter().collect();
    loop {
        let mut signs: BTreeMap<&Vec<u16>, [bool; 2]> = BTreeMap::new();
        for l in &used {
            for (key, n) in &l.p.0 {
                signs.entry(key).or_default()[usize::from(*n > RBig::ZERO)] = true;
            }
        }
        let before = used.len();
        used.retain(|l| l.p.0.keys().all(|k| signs[k] == [true, true]));
        if used.len() == before {
            break;
        }
    }
    let keys: BTreeSet<&Vec<u16>> = used.iter().flat_map(|l| l.p.0.keys()).collect();
    if used.iter().all(|l| !l.strict) || used.len() > 600 || keys.len() > 200 {
        return false;
    }
    // One row per term. The counts times these numbers have to add up to 0
    let mut rows: Vec<Vec<RBig>> = vec![];
    let mut solved: Vec<usize> = vec![];
    for key in keys {
        if Instant::now() > until {
            return false;
        }
        let mut row: Vec<RBig> = used
            .iter()
            .map(|l| l.p.0.get(key).cloned().unwrap_or(RBig::ZERO))
            .collect();
        for (r, &j) in rows.iter().zip(&solved) {
            take(&mut row, r, j);
        }
        if let Some(j) = row.iter().position(|n| !n.is_zero()) {
            rows.push(row);
            solved.push(j);
            let last = rows.len() - 1;
            turn(&mut rows, last, j);
        }
    }
    let mut goal: Vec<RBig> = used
        .iter()
        .map(|l| RBig::from(u8::from(l.strict)))
        .collect();
    for (r, &j) in rows.iter().zip(&solved) {
        take(&mut goal, r, j);
    }
    // Every count starts at 0. The lowest one goes first each time, which never goes round in circles.
    // Source: Bland's rule for the simplex method
    while let Some(j) = goal.iter().position(|n| *n > RBig::ZERO) {
        if Instant::now() > until {
            return false;
        }
        let stop = (0..rows.len())
            .filter(|&i| rows[i][j] > RBig::ZERO)
            .min_by_key(|&i| solved[i]);
        let Some(i) = stop else {
            let mut counts = vec![RBig::ZERO; used.len()];
            counts[j] = RBig::ONE;
            for (r, &k) in rows.iter().zip(&solved) {
                counts[k] = -r[j].clone();
            }
            return proves(&used, &counts);
        };
        solved[i] = j;
        turn(&mut rows, i, j);
        take(&mut goal, &rows[i], j);
    }
    false
}

// Clears column j of a row with the help of another that has 1 there
fn take(row: &mut [RBig], other: &[RBig], j: usize) {
    let n = row[j].clone();
    if n.is_zero() {
        return;
    }
    for (a, b) in row.iter_mut().zip(other) {
        if !b.is_zero() {
            *a -= &n * b;
        }
    }
}

// Makes row i the one that says what count j is
fn turn(rows: &mut [Vec<RBig>], i: usize, j: usize) {
    let n = rows[i][j].clone();
    rows[i].iter_mut().for_each(|a| *a /= &n);
    let row = rows[i].clone();
    for (k, other) in rows.iter_mut().enumerate() {
        if k != i {
            take(other, &row, j);
        }
    }
}

// The proof itself, added up again from the start
fn proves(lines: &[&Line], counts: &[RBig]) -> bool {
    let mut sum = Poly::default();
    let mut strict = false;
    for (l, n) in lines.iter().zip(counts) {
        if *n < RBig::ZERO {
            return false;
        }
        strict |= l.strict && !n.is_zero();
        sum = sum.add(&l.p.scale(n));
    }
    strict && sum.is_zero()
}
