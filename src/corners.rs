use super::{
    calculus::poly_in,
    eval::join,
    expr::{Expr, Num, Sym, add, expand, int, list, negate, pow, ratio, raw, sqrt, truth},
    gaps::{by_cases, gaps},
    reduce,
    simplify::{Facts, simplify},
    turns::{Turns, smooth},
};
use dashu::rational::RBig;
use std::{
    collections::{BTreeMap, BTreeSet},
    time::{Duration, Instant},
};

// Part of a range where f is one plain formula
pub struct Stretch {
    pub f: Expr,
    pub lo: Expr,
    pub hi: Expr,
}

pub struct Split {
    pub parts: Vec<Stretch>,
    // Every end is an exact place, not a long decimal
    pub exact: bool,
}

// Cuts a range where Abs, Max or a list of cases changes its formula, such as at 0 for Abs[x].
// None if nothing changes, or one of those places may be missing
pub fn split(
    f: &Expr,
    x: &Expr,
    lo: &Expr,
    hi: &Expr,
    facts: &Facts,
) -> Result<Option<Split>, String> {
    let Sym(name) = x else { return Ok(None) };
    if smooth(f) || order(lo, hi, facts) != Some(-1) {
        return Ok(None);
    }
    let steps = f.swap_with(&mut |p| {
        p.is("HeavisideTheta")
            .then(|| raw("UnitStep", p.args().to_vec()))
    });
    // Max[x, x + 1] is settled before anything is cut
    let f = settle(&by_cases(&steps), &BTreeMap::new(), facts);
    let mut tests = BTreeSet::new();
    find_tests(&f, x, &mut tests);
    if tests.is_empty() {
        let (lo, hi) = (lo.clone(), hi.clone());
        return Ok(smooth(&f).then(|| Split {
            parts: vec![Stretch { f, lo, hi }],
            exact: true,
        }));
    }

    let plain = |e: &Expr| !e.infinite() && e.letters().is_empty();
    let ends = [lo, hi].map(|e| plain(e).then_some(e));
    let mut limits = vec![];
    if plain(lo) {
        limits.push(raw("Less", vec![lo.clone(), x.clone()]));
    }
    if plain(hi) {
        limits.push(raw("Less", vec![x.clone(), hi.clone()]));
    }
    let turns = Turns::new(name, ends, Instant::now() + Duration::from_secs(3));
    // A test with a pole, such as 1/x < 2, also changes there. The range is cut at the poles first
    let mut poles = BTreeSet::new();
    for u in &tests {
        if u.letters().len() > 1 || turns.covers(u) {
            continue;
        }
        for g in gaps(u).unwrap_or(vec![raw("Less", vec![])]) {
            if !g.is("Equal") {
                return Ok(None);
            }
            poles.insert(&g.args()[1] - &g.args()[0]);
        }
    }
    let cut_at = if poles.is_empty() { &tests } else { &poles };

    let mut exact = true;
    let mut curves = BTreeMap::new();
    let mut stops = vec![lo.clone(), hi.clone()];
    for u in cut_at {
        let places = if u.letters().len() > 1 {
            let Some((way, places)) = crossings(u, x, facts) else {
                return Ok(None);
            };
            curves.insert(u, (way, places.clone()));
            places
        } else {
            let Some(found) = reduce::roots(u, name, &limits) else {
                return Ok(None);
            };
            let mut places = vec![];
            for (e, v, proven) in found {
                exact &= proven;
                let long = RBig::try_from(v).map(Num);
                places.push(if proven {
                    e
                } else {
                    long.map_err(|_| "Too long a number")?
                });
            }
            places
        };
        for p in places {
            if let Err(i) = place_in(&stops, &p, facts)?
                && 0 < i
                && i < stops.len()
            {
                stops.insert(i, p);
            }
        }
    }
    if !poles.is_empty() && stops.len() == 2 {
        return Ok(None);
    }

    let mut parts = vec![];
    for pair in stops.windows(2) {
        let (lo, hi) = (&pair[0], &pair[1]);
        // No test changes in here, so any place inside will do
        let inside = match (lo.infinite(), hi.infinite()) {
            (false, false) => (lo + hi) / int(2),
            (false, true) => lo + int(1),
            (true, false) => hi - int(1),
            _ => int(0),
        };
        let mut signs = BTreeMap::new();
        if poles.is_empty() {
            for u in &tests {
                let s = match curves.get(u) {
                    // Past each place where it is 0 the sign turns over
                    Some((way, places)) => {
                        let above = places.iter().filter(|p| order(p, lo, facts) == Some(1));
                        if above.count() % 2 == 0 { *way } else { -way }
                    }
                    None => order(&u.swap(x, &inside), &int(0), facts).ok_or_else(|| {
                        format!("Whether {u} is above 0 is not known here. Say more in Assumptions")
                    })?,
                };
                signs.insert(u.clone(), s);
            }
        }
        parts.push(Stretch {
            f: settle(&f, &signs, facts),
            lo: lo.clone(),
            hi: hi.clone(),
        });
    }
    Ok(Some(Split { parts, exact }))
}

// Is a below b, the same or above it? None if that is not known.
// Never above counts as below, since a stretch without length adds nothing
pub fn order(a: &Expr, b: &Expr, facts: &Facts) -> Option<i32> {
    for (e, way) in [(a, 1), (b, -1)] {
        if e.infinite() {
            return Some(if e.leading_minus() { -way } else { way });
        }
    }
    let gap = simplify(&(a - b), facts);
    if gap.letters().is_empty() {
        return reduce::exact_sign(&gap);
    }
    match facts.sign(&gap) {
        (0, 0) => Some(0),
        (0 | 1, 1) => Some(1),
        (-1, 0 | -1) => Some(-1),
        _ => root_order(&gap, facts),
    }
}

// Sqrt[s] - r has the sign of s - r^2 where r is not below 0
fn root_order(gap: &Expr, facts: &Facts) -> Option<i32> {
    let (roots, rest): (Vec<Expr>, Vec<Expr>) = gap
        .terms()
        .into_iter()
        .partition(|t| t.factors().iter().any(|f| f.base_power().1 == ratio(1, 2)));
    let [root] = &roots[..] else { return None };
    let rest = add(rest);
    let way = match (facts.sign(root), facts.sign(&rest)) {
        ((0 | 1, _), (_, 0 | -1)) => 1,
        ((_, 0 | -1), (0 | 1, _)) => -1,
        _ => return None,
    };
    let squares = expand(&(pow(root.clone(), int(2)) - pow(rest, int(2))));
    match facts.sign(&simplify(&squares, facts)) {
        (0, 0) => Some(0),
        (0 | 1, 1) => Some(way),
        (-1, 0 | -1) => Some(-way),
        _ => None,
    }
}

// Where p goes among places in order. Ok if it is one of them
fn place_in(stops: &[Expr], p: &Expr, facts: &Facts) -> Result<Result<usize, usize>, String> {
    for (i, s) in stops.iter().enumerate() {
        match order(p, s, facts) {
            Some(0) => return Ok(Ok(i)),
            Some(-1) => return Ok(Err(i)),
            Some(_) => {}
            None => {
                return Err(format!(
                    "The answer depends on whether {p} is above {s}. Say which in Assumptions"
                ));
            }
        }
    }
    Ok(Err(stops.len()))
}

// Where a line or a parabola with letters in it goes through 0, and its sign past the last such place
fn crossings(u: &Expr, x: &Expr, facts: &Facts) -> Option<(i32, Vec<Expr>)> {
    let c = poly_in(&expand(u), x)?;
    let first = c.last()?;
    let up = match facts.sign(first) {
        (1, 1) => 1,
        (-1, -1) => -1,
        _ => return None,
    };
    let places = match &c[..] {
        [rest, slope] => vec![simplify(&(-rest / slope), facts)],
        [rest, slope, _] => {
            let spread = simplify(&(slope * slope - int(4) * first * rest), facts);
            match facts.sign(&spread) {
                (_, -1) => vec![],
                (0 | 1, _) => {
                    let root = sqrt(spread);
                    let half = int(2) * first;
                    let at = |s: i64| simplify(&((int(s) * &root - slope) / &half), facts);
                    vec![at(-1), at(1)]
                }
                _ => return None,
            }
        }
        _ => return None,
    };
    Some((up, places))
}

// The two sides of every comparison with x in it, apart from those that hold cases of their own
fn find_tests(e: &Expr, x: &Expr, out: &mut BTreeSet<Expr>) {
    if matches!(e.head(), "Less" | "LessEqual" | "Equal" | "Unequal") {
        let gap = &e.args()[1] - &e.args()[0];
        if gap.has(x) && smooth(&gap) {
            out.insert(gap);
        }
    }
    for a in e.args() {
        find_tests(a, x, out);
    }
}

// What is left of f once the signs of these tests are known
pub fn settle(f: &Expr, signs: &BTreeMap<Expr, i32>, facts: &Facts) -> Expr {
    let settle = |e: &Expr| settle(e, signs, facts);
    f.swap_with(&mut |p| match p.head() {
        "Less" | "LessEqual" | "Equal" | "Unequal" => {
            let (a, b) = (settle(&p.args()[0]), settle(&p.args()[1]));
            let (low, high) = match signs.get(&(&p.args()[1] - &p.args()[0])) {
                Some(s) => (*s as i8, *s as i8),
                None => facts.sign(&(&b - &a)),
            };
            let apart = low > 0 || high < 0;
            Some(match p.head() {
                "Less" if low > 0 => truth(true),
                "Less" if high <= 0 => truth(false),
                "LessEqual" if low >= 0 => truth(true),
                "LessEqual" if high < 0 => truth(false),
                head @ ("Equal" | "Unequal") if apart || (low, high) == (0, 0) => {
                    truth(apart == (head == "Unequal"))
                }
                head => raw(head, vec![a, b]),
            })
        }
        head @ ("And" | "Or") => {
            let all = p.args().iter().map(settle).collect();
            Some(join(head, all))
        }
        "Not" => Some(negate(&settle(&p.args()[0]))),
        "Piecewise" => {
            let mut cases = vec![];
            let mut last = p.args().get(1).map_or(int(0), settle);
            for pair in p.args()[0].args() {
                let [e, when] = pair.args() else { return None };
                let when = settle(when);
                if when.is_sym("False") {
                    continue;
                }
                let e = settle(e);
                if when.is_sym("True") {
                    last = e;
                    break;
                }
                cases.push(list(vec![e, when]));
            }
            Some(if cases.is_empty() {
                last
            } else {
                raw("Piecewise", vec![list(cases), last])
            })
        }
        _ => None,
    })
}
