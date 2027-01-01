use super::{
    calculus::line,
    eval::sign_of,
    expr::{Expr, Name, Num, Sym, int, negative, raw, truth},
    gaps::{by_cases, with_needs},
    name,
    poly::{Poly, Root, gcd, real_roots, remainder, sign_at},
    range::{Tape, range},
    real::{Big, Point, Real, is_neg, is_zero, plain, settled, size},
    root,
    search::{cases, ends, starting_box},
    simplify::{Desk, Facts, Verdict, is_zero_expr, settle_on, simplify},
    turns::Turns,
};
use dashu::{base::Abs, rational::RBig};
use std::time::{Duration, Instant};

// A condition as polynomials: p > 0, p >= 0 or p == 0
#[derive(Clone)]
struct Atom {
    p: Poly,
    head: String,
}

fn countable(e: &Expr, letters: &[&Expr]) -> bool {
    match e {
        Num(_) => true,
        Sym(s) => letters.contains(&e) || matches!(&**s, "True" | "False" | "Reals"),
        _ => {
            let known = match e.head() {
                "Power" => e.args()[1].whole().is_some(),
                "Plus" | "Times" | "Abs" | "Max" | "Min" | "Sign" | "UnitStep" | "Piecewise"
                | "List" => true,
                "And" | "Or" | "Not" | "Implies" | "Less" | "LessEqual" | "Equal" | "Unequal"
                | "Element" => true,
                _ => false,
            };
            known && e.args().iter().all(|p| countable(p, letters))
        }
    }
}

// Letter 0 is x and letter 1 is the one the answer is about
fn atoms(e: &Expr, x: &Expr, a: Option<&Expr>) -> Option<Vec<Vec<Atom>>> {
    let mut letters = vec![x];
    letters.extend(a);
    // by_cases rebuilds the arithmetic and can reduce x/x to 1.
    let full = by_cases(&with_needs(e)?);
    if !countable(&full, &letters) {
        return None;
    }
    let mut out = vec![];
    for case in cases(&full).ok()? {
        let mut all = vec![];
        for c in case {
            let gap = if c.is("Equal") {
                &c.args()[0] - &c.args()[1]
            } else {
                &c.args()[1] - &c.args()[0]
            };
            let desk = Desk::new(&[&gap], &Facts::default());
            let f = desk.read(&gap)?;
            // No bottom is 0 here, so a fraction is above 0 where top times bottom is
            let sign = if c.is("Equal") {
                f.top
            } else {
                f.top.mul(&f.bottom)
            };
            let mut p = Poly::default();
            for (key, n) in &sign.0 {
                let mut new = [0u16; 2];
                for (i, k) in key.iter().enumerate() {
                    if *k == 0 {
                        continue;
                    }
                    let l = &desk.letter_list()[i];
                    if l == x {
                        new[0] = *k;
                    } else if Some(l) == a {
                        new[1] = *k;
                    } else {
                        return None;
                    }
                }
                let mut part = Poly::num(n.clone());
                part = part.mul(&Poly::letter(0).pow(new[0] as u32));
                part = part.mul(&Poly::letter(1).pow(new[1] as u32));
                p = p.add(&part);
            }
            all.push(Atom {
                p,
                head: c.head().into(),
            });
        }
        out.push(all);
    }
    Some(out)
}

fn holds(a: &Atom, sign: i32) -> bool {
    match &*a.head {
        "Less" => sign > 0,
        "LessEqual" => sign >= 0,
        _ => sign == 0,
    }
}

// The determinant that is 0 exactly when p and q share a root in x
fn resultant(p: &Poly, q: &Poly) -> Poly {
    let (a, b) = (p.coeffs(0), q.coeffs(0));
    let (m, n) = (a.len() - 1, b.len() - 1);
    let size = m + n;
    let mut rows = vec![vec![Poly::default(); size]; size];
    for i in 0..n {
        for (k, c) in a.iter().rev().enumerate() {
            rows[i][i + k] = c.clone();
        }
    }
    for i in 0..m {
        for (k, c) in b.iter().rev().enumerate() {
            rows[n + i][i + k] = c.clone();
        }
    }
    // Bareiss elimination stays free of fractions
    let mut last = Poly::one();
    let mut flip = false;
    for k in 0..size {
        let Some(p) = (k..size).find(|&r| !rows[r][k].is_zero()) else {
            return Poly::default();
        };
        if p != k {
            rows.swap(p, k);
            flip = !flip;
        }
        for i in k + 1..size {
            for j in k + 1..size {
                let v = rows[i][j]
                    .mul(&rows[k][k])
                    .sub(&rows[i][k].mul(&rows[k][j]));
                rows[i][j] = v.divide(&last).unwrap();
            }
        }
        last = rows[k][k].clone();
    }
    if flip { last.scale(&(-1).into()) } else { last }
}

// Places where the picture in x can change as the other letter moves
fn borders(all: &[Vec<Atom>]) -> Vec<Poly> {
    let mut polys: Vec<Poly> = vec![];
    for a in all.iter().flatten() {
        for (f, _) in a.p.factor().1 {
            if !polys.contains(&f) {
                polys.push(f);
            }
        }
    }
    let mut out = vec![];
    for (i, p) in polys.iter().enumerate() {
        if p.degree(0) == 0 {
            out.push(p.clone());
            continue;
        }
        out.extend(p.coeffs(0).into_iter().filter(|c| c.constant().is_none()));
        if p.degree(0) > 1 {
            out.push(resultant(p, &p.diff(0)));
        }
        for q in &polys[i + 1..] {
            if q.degree(0) > 0 {
                out.push(resultant(p, q));
            }
        }
    }
    out.retain(|p| p.constant().is_none());
    out
}

// The roots of all the borders, with a plain number in every gap around them
fn places(borders: &[Poly], letter: usize) -> Vec<Root> {
    let mut parts: Vec<Poly> = vec![];
    for b in borders {
        let mut b = b.clone();
        for p in &parts {
            // What is left may still hold the shared factor more than once
            loop {
                let g = gcd(&b, p);
                if g.constant().is_some() {
                    break;
                }
                b = b.divide(&g).unwrap();
            }
        }
        parts.push(b);
    }
    let roots = real_roots(&parts, letter);
    let plain = |n: RBig| Root {
        lo: n.clone(),
        hi: n,
        f: Poly::default(),
    };
    if roots.is_empty() {
        return vec![plain(RBig::ZERO)];
    }
    let mut out = vec![plain(RBig::from((&roots[0].lo - RBig::ONE).floor()))];
    for (i, r) in roots.iter().enumerate() {
        out.push(r.clone());
        out.push(plain(match roots.get(i + 1) {
            Some(next) => {
                let gap = (&next.lo - &r.hi) / RBig::from(4);
                RBig::simplest_in(&r.hi + &gap, &next.lo - &gap)
            }
            None => RBig::from((&r.hi + RBig::ONE).ceil()),
        }));
    }
    out
}

impl Root {
    fn exact(&self) -> bool {
        self.lo == self.hi
    }

    // The sign of p here
    fn sign(&self, p: &Poly, letter: usize) -> i32 {
        if self.exact() {
            p.sign(letter, &self.lo)
        } else {
            sign_at(p, &self.f, letter, &self.lo, &self.hi)
        }
    }
}

// Does it hold for every x (or for some x) when the other letter sits at this place?
fn settle(all: &[Vec<Atom>], at: &Root, every: bool) -> Option<bool> {
    if at.exact() {
        let fixed: Vec<Vec<Atom>> = all
            .iter()
            .map(|c| {
                c.iter()
                    .map(|a| Atom {
                        p: a.p.swap(1, &Poly::num(at.lo.clone())),
                        head: a.head.clone(),
                    })
                    .collect()
            })
            .collect();
        let lines: Vec<Poly> = fixed
            .iter()
            .flatten()
            .map(|a| a.p.clone())
            .filter(|p| p.constant().is_none())
            .collect();
        let mut some = false;
        for x in places(&lines, 0) {
            let ok = fixed
                .iter()
                .any(|c| c.iter().all(|a| holds(a, x.sign(&a.p, 0))));
            if every && !ok {
                return Some(false);
            }
            some |= ok;
        }
        return Some(some);
    }
    // At a root that is no plain number, one strict condition over all x can still be settled:
    // it holds when the polynomial has no real root there and is above 0 somewhere
    let [case] = all else { return None };
    let [a] = &case[..] else { return None };
    if !every || a.head != "Less" {
        return None;
    }
    let mut c = a.p.coeffs(0);
    let strip = |c: &mut Vec<Poly>| {
        while c.last().is_some_and(|p| at.sign(p, 1) == 0) {
            c.pop();
        }
    };
    strip(&mut c);
    if c.is_empty() {
        return Some(false);
    }
    if c.len() == 1 {
        return Some(at.sign(&c[0], 1) > 0);
    }
    // A chain of remainders counts the real roots. Signs are taken at the place itself
    let slope: Vec<Poly> = c[1..]
        .iter()
        .enumerate()
        .map(|(k, p)| p.scale(&RBig::from(k as i64 + 1)))
        .collect();
    let mut chain = vec![c.clone(), slope];
    loop {
        let n = chain.len();
        let (p, q) = (&chain[n - 2], &chain[n - 1]);
        if q.len() <= 1 {
            break;
        }
        let steps = p.len() - q.len() + 1;
        let mut r = remainder(p, q);
        // Scaling by an odd power of a negative number would turn the sign
        let turned = steps % 2 == 1 && at.sign(q.last().unwrap(), 1) < 0;
        if !turned {
            r.iter_mut().for_each(|p| *p = p.scale(&(-1).into()));
        }
        strip(&mut r);
        if r.is_empty() {
            break;
        }
        chain.push(r);
    }
    let changes = |up: bool| {
        let (mut last, mut out) = (0, 0);
        for q in &chain {
            let mut s = at.sign(q.last().unwrap(), 1);
            if !up && q.len() % 2 == 0 {
                s = -s;
            }
            if s != 0 && last != 0 && s != last {
                out += 1;
            }
            if s != 0 {
                last = s;
            }
        }
        out
    };
    if changes(false) != changes(true) {
        return Some(false);
    }
    Some(at.sign(c.last().unwrap(), 1) > 0)
}

// Joins the places where it holds into ranges. good is gap, edge, gap, edge, ..., gap
fn describe(a: &Expr, edges: &[Expr], good: &[bool]) -> Expr {
    let less = |strict: bool, p: &Expr, q: &Expr| {
        raw(
            if strict { "Less" } else { "LessEqual" },
            vec![p.clone(), q.clone()],
        )
    };
    let mut out = vec![];
    let mut i = 0;
    while i < good.len() {
        if !good[i] {
            i += 1;
            continue;
        }
        let from = i;
        while i + 1 < good.len() && good[i + 1] {
            i += 1;
        }
        let to = i;
        i += 1;
        if from == to && from % 2 == 1 {
            out.push(raw("Equal", vec![a.clone(), edges[from / 2].clone()]));
            continue;
        }
        let mut parts = vec![];
        if from > 0 {
            parts.push(less(from % 2 == 0, &edges[(from - 1) / 2], a));
        }
        if to + 1 < good.len() {
            parts.push(less(to % 2 == 0, a, &edges[to / 2]));
        }
        out.push(match parts.len() {
            0 => truth(true),
            1 => parts.pop().unwrap(),
            _ => raw("And", parts),
        });
    }
    match out.len() {
        0 => truth(false),
        1 => out.pop().unwrap(),
        _ => raw("Or", out),
    }
}

fn describe_places(a: &Expr, places: &[Root], good: &[bool], letter: usize) -> Option<Expr> {
    let edges: Vec<&Root> = places.iter().skip(1).step_by(2).collect();
    let mut names = vec![];
    for (i, r) in edges.iter().enumerate() {
        if r.exact() {
            names.push(Num(r.lo.clone()));
            continue;
        }
        // Both lists hold every root of f in order
        let before = edges[..i].iter().filter(|e| e.f == r.f).count();
        names.push(root::named(&r.f, letter)?.get(before)?.clone());
    }
    Some(describe(a, &names, good))
}

// For which values of a does the condition hold for every x, or for some x?
pub fn over_all(e: &Expr, x: &Expr, a: &Expr, every: bool) -> Option<Expr> {
    let all = atoms(e, x, Some(a))?;
    let spots = places(&borders(&all), 1);
    let mut good = vec![];
    for p in &spots {
        good.push(settle(&all, p, every)?);
    }
    describe_places(a, &spots, &good, 1)
}

// Every x that fits a polynomial condition
pub fn ranges(e: &Expr, x: &Expr) -> Option<Expr> {
    let all = atoms(e, x, None)?;
    let lines: Vec<Poly> = all
        .iter()
        .flatten()
        .map(|a| a.p.clone())
        .filter(|p| p.constant().is_none())
        .collect();
    let spots = places(&lines, 0);
    let good: Vec<bool> = spots
        .iter()
        .map(|p| {
            all.iter()
                .any(|c| c.iter().all(|a| holds(a, p.sign(&a.p, 0))))
        })
        .collect();
    describe_places(x, &spots, &good, 0)
}

// Does a polynomial condition in x alone hold everywhere?
pub fn always(e: &Expr, x: &Expr) -> Option<bool> {
    Some(ranges(e, x)?.is_sym("True"))
}

// a x^2 + b x + c > 0 for every x, with letters for a, b and c
pub fn curve(e: &Expr, x: &Expr, facts: &Facts) -> Option<Expr> {
    if !(e.is("Less") || e.is("LessEqual")) {
        return None;
    }
    let c = super::calculus::poly_in(&(&e.args()[1] - &e.args()[0]), x)?;
    if c.len() != 3 {
        return None;
    }
    let strict = e.is("Less");
    let less = |s: bool, p: Expr, q: Expr| raw(if s { "Less" } else { "LessEqual" }, vec![p, q]);
    let spread = simplify(&(&c[1] * &c[1] - int(4) * &c[2] * &c[0]), facts);
    let below = less(strict, spread, int(0));
    if facts.is_positive(&c[2]) {
        return Some(below);
    }
    if facts.is_negative(&c[2]) {
        return Some(truth(false));
    }
    let flat = raw(
        "And",
        vec![
            raw("Equal", vec![c[2].clone(), int(0)]),
            raw("Equal", vec![c[1].clone(), int(0)]),
            less(strict, int(0), c[0].clone()),
        ],
    );
    Some(raw(
        "Or",
        vec![
            raw("And", vec![less(true, int(0), c[2].clone()), below]),
            flat,
        ],
    ))
}

// A number between two others with few digits
fn short_between(a: &Big, b: &Big) -> Expr {
    let real = Real::new(400);
    let middle = (a + b) * real.float(0.5);
    let near = real.float(plain(&middle));
    let good = if &near > a && &near < b { near } else { middle };
    Num(RBig::try_from(good).unwrap())
}

// Every root of f between two numbers. Each piece either cannot hold 0, or f only rises or falls on it.
// None when a piece never settles, as with a curve that only touches 0
pub fn isolate(f: &Expr, x: &Name, lo: f64, hi: f64) -> Option<Vec<Big>> {
    let tape = Tape::new(f, std::slice::from_ref(x)).ok()?;
    let real = Real::new(400);
    let value = |t: f64| settled(f, &Point::from([(x.clone(), real.float(t))]), 90);
    let mut seen = vec![];
    let mut todo = vec![(lo, hi)];
    let mut out: Vec<Big> = vec![];
    // A range such as 0 to 10^-12 needs pieces far shorter than 1
    let fine = 1e-10 * (hi - lo).min(1.0);
    let mut count = 0;
    while let Some((a, b)) = todo.pop() {
        count += 1;
        if count > 200_000 || out.len() > 300 {
            return None;
        }
        let r = tape.run(&[range(a, b)], &mut seen);
        if r.empty() || r.lo > 0.0 || r.hi < 0.0 || r.off {
            continue;
        }
        let slope = tape.slopes(&seen, 1).map(|s| s[0]);
        if r.solid
            && let Some(s) = slope
            && (s.lo > 0.0 || s.hi < 0.0)
        {
            let (p, q) = (value(a)?, value(b)?);
            let v = if is_zero(&p) {
                real.float(a)
            } else if is_zero(&q) {
                real.float(b)
            } else if is_neg(&p) != is_neg(&q) {
                crossing(f, x, [a, b], is_neg(&p))?
            } else {
                continue;
            };
            // Two pieces that share an end can both report it
            if out.last() != Some(&v) {
                out.push(v);
            }
            continue;
        }
        let m = a + (b - a) / 2.0;
        if b - a < fine + 1e-10 * a.abs() || m <= a || m >= b {
            return None;
        }
        todo.push((m, b));
        todo.push((a, m));
    }
    Some(out)
}

// The root between two numbers where f only rises or only falls. Newton steps can leave the piece,
// so it is halved until they stay inside
fn crossing(f: &Expr, x: &Name, [mut a, mut b]: [f64; 2], low: bool) -> Option<Big> {
    let mut real = Real::new(420);
    for _ in 0..80 {
        let m = a + (b - a) / 2.0;
        if m <= a || m >= b {
            return None;
        }
        let mut at = Point::from([(x.clone(), real.float(m))]);
        if settle_on(std::slice::from_ref(f), &mut at, &mut real)
            && at[x] > real.float(a)
            && at[x] < real.float(b)
        {
            return at.remove(x);
        }
        let here = settled(f, &Point::from([(x.clone(), real.float(m))]), 90)?;
        if is_zero(&here) {
            return Some(real.float(m));
        }
        if is_neg(&here) == low {
            a = m;
        } else {
            b = m;
        }
    }
    None
}

// Every root of f where these limits hold, by name where one fits, and whether that name is proven.
// A root just past a limit can be among them. None if one may be missing
pub fn roots(f: &Expr, x: &Name, limits: &[Expr]) -> Option<Vec<(Expr, Big, bool)>> {
    let letter = Sym(x.clone());
    if let Some(Num(n)) = line(f, &letter)
        && !n.is_zero()
    {
        let e = simplify(&(-f.swap(&letter, &int(0)) / Num(n)), &Facts::default());
        let v = settled(&e, &Point::new(), 110)?;
        return Some(vec![(e, v, true)]);
    }
    let range = starting_box(limits, std::slice::from_ref(x)).ok()?[0];
    let found = if range.width().is_finite() {
        isolate(f, x, range.lo, range.hi)
    } else {
        None
    };
    let found = match found {
        Some(all) => all,
        None => {
            let mut above = vec![];
            for c in limits.iter().filter(|c| c.is("Less") || c.is("LessEqual")) {
                let gap = &c.args()[1] - &c.args()[0];
                if line(&gap, &letter).is_some_and(|s| s.num().is_some_and(|n| !n.is_zero())) {
                    above.push((gap, c.is("Less")));
                }
            }
            let ends = ends(&above, &letter)?;
            let until = Instant::now() + Duration::from_secs(4);
            Turns::new(x, [0, 1].map(|i| ends[i].as_ref().map(|e| &e.0)), until).roots(f)?
        }
    };
    let mut out = vec![];
    for v in found {
        let named = name::closed_form(&v, &name::hints(&[f], &letter), 56);
        let proven = named.as_ref().is_some_and(|e| {
            matches!(
                is_zero_expr(&f.swap(&letter, e), &Facts::default()),
                Verdict::Proven
            )
        });
        let e = match named {
            Some(e) => e,
            None => super::eval::plain_number(&v, 20)?,
        };
        out.push((e, v, proven));
    }
    out.sort_by(|a, b| a.1.partial_cmp(&b.1).unwrap());
    Some(out)
}

// Formulas that hold every root of f between them. The poles of f are places without a value
fn root_parts(f: &Expr) -> Vec<Expr> {
    let desk = Desk::new(&[f], &Facts::default());
    let tops = match desk.read(f) {
        Some(r) => r
            .top
            .factor()
            .1
            .iter()
            .map(|(p, _)| desk.write(p))
            .collect(),
        None => vec![f.clone()],
    };
    let mut out = vec![];
    for p in tops.iter().flat_map(|t| t.factors()) {
        let (base, k) = p.base_power();
        out.push(if k.num().is_some_and(|n| !negative(n)) {
            base
        } else {
            p
        });
    }
    out
}

// A place where a condition may change
struct Edge {
    name: Expr,
    v: Big,
    // Is the name proven?
    exact: bool,
    // The conditions whose two sides meet here
    met: Vec<Expr>,
}

// Where to try the conditions
enum Place<'a> {
    Edge(&'a Edge),
    Between(&'a Expr),
}

// The sign at an exact place. None where it is too close to 0 or too large to tell
pub fn exact_sign(e: &Expr) -> Option<i32> {
    let e = simplify(e, &Facts::default());
    let s = sign_of(&e)?;
    let known = s != 0 || matches!(is_zero_expr(&e, &Facts::default()), Verdict::Proven);
    known.then_some(s)
}

// The sign at an edge known to about 120 digits. None where a hair to the side gives another number
fn sign_near(e: &Expr, x: &Name, v: &Big) -> Option<i32> {
    match Facts::default().sign(e) {
        (1, 1) => return Some(1),
        (-1, -1) => return Some(-1),
        _ => {}
    }
    let mut real = Real::new(400);
    let hair = real.int(1) + real.whole_power(&real.int(2), -300)?;
    let here = real.value(e, &Point::from([(x.clone(), v.clone())]))?;
    let there = real.value(e, &Point::from([(x.clone(), v * hair)]))?;
    let steady = !is_zero(&here) && size(&(&here - there)) < size(&here) - 30;
    steady.then(|| if is_neg(&here) { -1 } else { 1 })
}

// Does every condition hold here? None where a number in one of them cannot be worked out
fn fits(case: &[Expr], x: &Name, place: &Place) -> Option<bool> {
    // What is 0 at an edge must not come out a hair below it, where a root has no value
    let mut same = vec![];
    if let Place::Edge(edge) = place {
        for c in case.iter().filter(|c| edge.met.contains(c)) {
            let (a, b) = (&c.args()[0], &c.args()[1]);
            same.push(if a.num().is_some() {
                (b.clone(), a.clone())
            } else {
                (a.clone(), b.clone())
            });
        }
    }
    let letter = Sym(x.clone());
    let mut open = false;
    for c in case {
        let gap = &c.args()[1] - &c.args()[0];
        let sign = match place {
            Place::Edge(edge) if edge.met.contains(c) => Some(0),
            Place::Edge(edge) if edge.exact => exact_sign(&gap.swap(&letter, &edge.name)),
            Place::Edge(edge) => sign_near(&gap.swap_all(&same), x, &edge.v),
            Place::Between(e) => exact_sign(&gap.swap(&letter, e)),
        };
        let good = match (sign, c.head()) {
            (None, _) => {
                open = true;
                continue;
            }
            (Some(s), "Less") => s > 0,
            (Some(s), "LessEqual") => s >= 0,
            (Some(s), _) => s == 0,
        };
        if !good {
            return Some(false);
        }
    }
    (!open).then_some(true)
}

// Where a condition in x with curves such as Sin[x] holds, between plain limits
pub fn curved(e: &Expr, x: &Name) -> Result<(Expr, bool), String> {
    let full = with_needs(e).ok_or("It is not known where this has a value")?;
    let all = cases(&full).map_err(|e| e.to_string())?;
    let mut edges: Vec<Edge> = vec![];
    for case in &all {
        let limits = starting_box(case, std::slice::from_ref(x)).map_err(|e| e.to_string())?[0];
        if limits.empty() {
            continue;
        }
        for c in case {
            for part in root_parts(&(&c.args()[1] - &c.args()[0])) {
                let Some(found) = roots(&part, x, case) else {
                    return Err(if limits.width().is_finite() {
                        "A curve that jumps, or only touches the limit, cannot be told from one that crosses it".into()
                    } else {
                        format!("Give {x} plain limits, such as 0 <= {x} <= 10")
                    });
                };
                for (name, v, exact) in found {
                    // Two exact places can be closer together than these digits show
                    let same = |o: &&mut Edge| {
                        let near = o.v == v || size(&(&o.v - &v)) < size(&v) - 180;
                        let exact = o.exact && exact;
                        near && (!exact || exact_sign(&(&o.name - &name)) == Some(0))
                    };
                    match edges.iter_mut().find(same) {
                        Some(old) => {
                            if exact && !old.exact {
                                (old.name, old.exact) = (name, true);
                            }
                            old.met.push(c.clone());
                        }
                        None => edges.push(Edge {
                            name,
                            v,
                            exact,
                            met: vec![c.clone()],
                        }),
                    }
                }
            }
        }
    }
    edges.sort_by(|a, b| a.v.partial_cmp(&b.v).unwrap());
    for pair in edges.windows(2) {
        let (a, b) = (&pair[0], &pair[1]);
        if size(&(&b.v - &a.v)) < size(&b.v) - 300 {
            return Err(format!(
                "{} and {} are too close together to tell apart",
                a.name, b.name
            ));
        }
    }
    let one = Real::new(400).int(1);
    let proven = edges.iter().all(|e| e.exact);
    let mut good = vec![];
    for i in 0..=2 * edges.len() {
        let k = i / 2;
        let middle;
        let place = if i % 2 == 1 {
            Place::Edge(&edges[k])
        } else {
            middle = match (
                k.checked_sub(1).map(|j| &edges[j].v),
                edges.get(k).map(|e| &e.v),
            ) {
                (Some(a), Some(b)) => short_between(a, b),
                // A step of 1 is lost next to 10^140
                (Some(a), None) => short_between(a, &(a + a.clone().abs() + &one)),
                (None, Some(b)) => short_between(&(b - b.clone().abs() - &one), b),
                (None, None) => int(0),
            };
            Place::Between(&middle)
        };
        let mut hit = false;
        let mut open = false;
        for case in &all {
            match fits(case, x, &place) {
                Some(yes) => hit |= yes,
                None => open = true,
            }
        }
        if open && !hit {
            return Err(format!(
                "Next to {x} == {} a number is too large, or too close to 0, to work out",
                match &place {
                    Place::Between(e) => e.to_string(),
                    Place::Edge(edge) => super::simplify::short(plain(&edge.v)),
                }
            ));
        }
        good.push(hit);
    }
    let edges: Vec<Expr> = edges.into_iter().map(|e| e.name).collect();
    Ok((describe(&Sym(x.clone()), &edges, &good), proven))
}
