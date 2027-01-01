use super::{
    calculus::poly_in,
    expr::{Call, Expr, Name, Num, Sym, int, is_whole, negative, ratio, sym},
    poly::{Poly, real_roots},
    real::{Point, Real, is_zero, plain, settled, size},
    simplify::{Dice, Facts},
};
use dashu::rational::RBig;
use std::collections::{BTreeMap, BTreeSet};

// Where two formulas are not the same
pub enum Miss {
    Apart(Point),
    // Only one of them has a value. The mark says whether it is the first
    Blank(Point, bool),
}

// A new piece of a formula starts where this part is 0, or with the mark wherever it is whole
pub type Edge = (Expr, bool);

pub fn edges(e: &Expr, out: &mut BTreeSet<Edge>) {
    let Call(head, args) = e else { return };
    for a in args {
        edges(a, out);
    }
    let mut zero = |u: Expr| {
        out.insert((u, false));
    };
    match (&**head, &args[..]) {
        ("Abs" | "Sign" | "UnitStep" | "HeavisideTheta" | "Log", [u]) => zero(u.clone()),
        ("Power", [u, k]) if !k.num().is_some_and(|k| is_whole(k) && !negative(k)) => {
            zero(u.clone())
        }
        ("Less" | "LessEqual" | "Equal" | "Unequal", [u, v]) => zero(u - v),
        ("Max" | "Min", all) => {
            for (i, u) in all.iter().enumerate() {
                all[i + 1..].iter().for_each(|v| zero(u - v));
            }
        }
        ("ArcSin" | "ArcCos" | "ArcTanh" | "ArcCosh", [u]) => {
            zero(u - int(1));
            zero(u + int(1));
        }
        ("ArcTan", [u, v]) => {
            zero(u.clone());
            zero(v.clone());
        }
        ("Floor" | "Ceiling", [u]) => _ = out.insert((u.clone(), true)),
        ("Round", [u]) => _ = out.insert((u + ratio(1, 2), true)),
        ("Mod", [u, v]) => _ = out.insert((u / v, true)),
        ("Sin" | "Cos" | "Tan", [u]) => _ = out.insert((int(2) * u / sym("Pi"), true)),
        _ => {}
    }
}

// Without any of these, two formulas that are the same around one point are the same everywhere
fn has_pieces(e: &Expr) -> bool {
    let root = e.is("Power")
        && !e.args()[0].letters().is_empty()
        && !e.args()[1].num().is_some_and(is_whole);
    let steps = [
        "Abs",
        "Sign",
        "UnitStep",
        "HeavisideTheta",
        "Max",
        "Min",
        "Floor",
        "Ceiling",
        "Round",
        "Mod",
        "If",
        "Piecewise",
        "Less",
        "LessEqual",
        "Equal",
        "Unequal",
        "Log",
        "ArcSin",
        "ArcCos",
        "ArcTan",
        "ArcSinh",
        "ArcCosh",
        "ArcTanh",
    ];
    root || steps.contains(&e.head()) || e.args().iter().any(has_pieces)
}

// Subtraction can cancel a shared letter or a shared gap. Check the original
// sides at the proposed point before calling it a difference.
pub fn check_miss(a: &Expr, b: &Expr, at: &Point, facts: &Facts) -> Option<Miss> {
    let mut names = a.letters();
    names.extend(b.letters());
    let mut full = at.clone();
    if names.iter().any(|n| !at.contains_key(n)) {
        for (name, value) in facts.fine_sample(&names, 1)? {
            full.entry(name).or_insert(value);
        }
    }
    compare(a, b, &full, &mut Real::new(300))
}

fn compare(a: &Expr, b: &Expr, at: &Point, real: &mut Real) -> Option<Miss> {
    real.huge = false;
    real.blurred = false;
    real.close = false;
    let (p, q) = (real.value(a, at), real.value(b, at));
    if let (Some(p), Some(q)) = (&p, &q) {
        // The largest term says how much had to cancel, which matters most next to 0
        let mut most = size(p).max(size(q));
        for t in a.terms().iter().chain(&b.terms()) {
            most = real.value(t, at).map_or(most, |v| most.max(size(&v)));
        }
        let near = p == q || size(&(p - q)) < most - 200;
        let sure = near && !real.blurred && !real.close;
        let apart = !sure && settled(&(a - b), at, 20).is_some_and(|v| !is_zero(&v));
        return apart.then(|| Miss::Apart(at.clone()));
    }
    // More digits can still settle a step that was too close to call
    let mut fine = Real::new(4 * real.bits);
    let mut found = |e| fine.value(e, at).is_some() || settled(e, at, 20).is_some();
    let first = p.is_some() || found(a);
    let second = q.is_some() || found(b);
    (first != second && !real.huge && !fine.huge).then(|| Miss::Blank(at.clone(), first))
}

// How far whole letters are followed to each side. A remainder has come round by then, or there are too many to try
fn reach(e: &Expr, letters: usize) -> Option<i64> {
    fn largest(e: &Expr) -> f64 {
        if let Num(n) = e {
            let (up, down) = (
                n.numerator().to_f64().value(),
                n.denominator().to_f64().value(),
            );
            return up.abs().max(down);
        }
        e.args().iter().map(largest).fold(0.0, f64::max)
    }
    let most = match letters {
        1 => 2000,
        2 => 70,
        3 => 13,
        _ => 5,
    };
    let round = largest(e);
    (round <= 2.0 * most as f64).then(|| (round as i64).clamp(most.min(60), most))
}

fn comes_round(e: &Expr, facts: &Facts) -> bool {
    let steps = ["Mod", "Floor", "Ceiling", "Round", "Sin", "Cos", "Tan"];
    let here = steps.contains(&e.head()) && e.letters().iter().any(|n| facts.whole.contains(n));
    here || e.args().iter().any(|a| comes_round(a, facts))
}

// Mod[n^138, 139] is 1 except at every 139th number, so points at random do not settle it
pub fn too_many(e: &Expr, facts: &Facts) -> bool {
    let whole = e
        .letters()
        .iter()
        .filter(|n| facts.whole.contains(*n))
        .count();
    comes_round(e, facts) && reach(e, whole).is_none()
}

// Every whole number up to there, one by one. The letters that are not whole stay where they are
fn whole_miss(a: &Expr, b: &Expr, facts: &Facts, limits: &[Expr], real: &mut Real) -> Option<Miss> {
    let gap = a - b;
    let all = gap.letters();
    let names: Vec<&Name> = all.iter().filter(|n| facts.whole.contains(*n)).collect();
    if names.is_empty() || !comes_round(&gap, facts) {
        return None;
    }
    let far = reach(&gap, names.len())?;
    let mut at = facts.sample(&all, 1)?;
    let side = 2 * far + 1;
    let count = side.pow(names.len().min(4) as u32);
    let mut blank = None;
    for k in 0..count {
        let mut left = k;
        for n in names.iter().take(4) {
            // 0, 1, -1, 2, -2 and so on, so that the first miss is a small one
            let i = left % side;
            left /= side;
            at.insert(
                (*n).clone(),
                real.int(if i % 2 == 1 { (i + 1) / 2 } else { -i / 2 }),
            );
        }
        if limits.iter().any(|c| real.holds(c, &at) != Some(true)) {
            continue;
        }
        match compare(a, b, &at, real) {
            Some(Miss::Apart(at)) => return Some(Miss::Apart(at)),
            miss => blank = blank.or(miss),
        }
    }
    blank
}

// Every x where a polynomial gets to k, from its parts next to 1, x, x^2 and so on
fn places(c: &[Expr], k: i64, real: &mut Real) -> Option<Vec<Expr>> {
    if let [start, slope] = c {
        return Some(vec![(int(k) - start) / slope]);
    }
    let mut all = vec![];
    for (i, c) in c.iter().enumerate() {
        let n = match c {
            Num(n) => n.clone(),
            c => RBig::try_from(real.value(c, &Point::new())?).ok()?,
        };
        let shift = if i == 0 { RBig::from(k) } else { RBig::ZERO };
        all.push(Poly::num(n - shift));
    }
    let roots = real_roots(&[Poly::from_coeffs(0, &all)], 0);
    let middle = |lo: RBig, hi: RBig| Num((lo + hi) / RBig::from(2));
    Some(roots.into_iter().map(|r| middle(r.lo, r.hi)).collect())
}

// Tries two formulas on both sides of every edge, close to 0 and far out, and right at the edges.
// One letter moves at a time, and the next one starts from a place that was just tried
pub fn first_miss(a: &Expr, b: &Expr, facts: &Facts) -> Option<Miss> {
    if !has_pieces(a) && !has_pieces(b) {
        return None;
    }
    let limits = facts.condition();
    let mut names = a.letters();
    names.extend(b.letters());
    let mut all = BTreeSet::new();
    for e in [a, b].into_iter().chain(&limits) {
        names.extend(e.letters());
        edges(e, &mut all);
    }
    let mut real = Real::new(300);
    let mut blank = whole_miss(a, b, facts, &limits, &mut real);
    if let Some(Miss::Apart(_)) = blank {
        return blank;
    }
    if !facts.zero.is_empty() {
        // An equation leaves no straight line to walk along
        for seed in 1..=24 {
            let at = facts.fine_sample(&names, seed)?;
            match compare(a, b, &at, &mut real) {
                Some(Miss::Apart(at)) => return Some(Miss::Apart(at)),
                miss => blank = blank.or(miss),
            }
        }
        return blank;
    }
    let names: Vec<Name> = names.into_iter().collect();
    let mut dice = Dice(0x2545_F491_4F6C_DD1D);
    let mut here: BTreeMap<Name, RBig> = BTreeMap::new();
    for n in &names {
        here.insert(n.clone(), exact(4.0 * dice.next() - 2.0, n, facts)?);
    }
    let alone = names.len() == 1;
    let rounds = if alone { 1 } else { (12 * names.len()).min(48) };
    for round in 0..rounds {
        let name = &names[round % names.len()];
        let x = Sym(name.clone());
        let mut rest: Vec<(Expr, Expr)> = vec![];
        for (n, v) in here.iter().filter(|h| h.0 != name) {
            rest.push((Sym(n.clone()), Num(v.clone())));
        }
        let mut stops: Vec<(f64, Expr)> = vec![];
        // Single edges come first. A step that repeats is then followed around 0 and around each of them
        for (u, repeats) in all
            .iter()
            .filter(|e| !e.1)
            .chain(all.iter().filter(|e| e.1))
        {
            let u = u.swap_all(&rest);
            let Some(c) = poly_in(&u, &x).filter(|c| (2..14).contains(&c.len())) else {
                continue;
            };
            let mut turns = BTreeSet::from([0]);
            if *repeats {
                turns.extend(-6..=6);
                for near in stops.iter().map(|s| s.0).take(8).collect::<Vec<_>>() {
                    let near = Num(RBig::try_from(near).ok()?);
                    let part = real.value(&u.swap(&x, &near), &Point::new())?;
                    let k = plain(&part).clamp(-1e15, 1e15) as i64;
                    turns.extend(k - 3..=k + 3);
                }
            }
            for k in turns {
                for place in places(&c, k, &mut real).unwrap_or_default() {
                    let v = real.value(&place, &Point::new());
                    stops.extend(v.map(|v| (plain(&v), place)).filter(|s| s.0.is_finite()));
                }
            }
        }
        stops.sort_by(|p, q| p.0.total_cmp(&q.0));
        stops.dedup_by(|p, q| p.0 == q.0);

        let mut tries = vec![];
        for pair in stops.windows(2) {
            for _ in 0..if alone { 3 } else { 1 } {
                tries.push(pair[0].0 + (pair[1].0 - pair[0].0) * dice.next());
            }
        }
        let (low, high) = match &stops[..] {
            [] => (0.0, 0.0),
            all => (all[0].0, all[all.len() - 1].0),
        };
        for k in 0..if alone { 9 } else { 2 } {
            let size = if alone { k as f64 } else { 8.0 * dice.next() };
            let far = 10f64.powf(size + dice.next() - 3.0);
            tries.extend([low - far, high + far, -far, far]);
        }
        // A piece can be short next to all the others, so every edge is also left step by step
        for _ in 0..if alone {
            stops.len().min(24)
        } else {
            2.min(stops.len())
        } {
            let edge = stops[(dice.next() * stops.len() as f64) as usize].0;
            for k in 0..if alone { 8 } else { 3 } {
                let size = if alone { k as f64 } else { 8.0 * dice.next() };
                let step = 10f64.powf(size + dice.next() - 4.0);
                tries.extend([edge - step, edge + step]);
            }
        }
        let mut fits = vec![];
        for t in tries {
            let Some(v) = exact(t, name, facts) else {
                continue;
            };
            here.insert(name.clone(), v.clone());
            let at = here.iter().map(|h| (h.0.clone(), real.num(h.1))).collect();
            if limits.iter().any(|c| real.holds(c, &at) != Some(true)) {
                continue;
            }
            fits.push(v);
            match compare(a, b, &at, &mut real) {
                Some(Miss::Apart(at)) => return Some(Miss::Apart(at)),
                miss => blank = blank.or(miss),
            }
        }
        // A value that is only missing right at an edge is a gap without width, so just a difference counts there
        for (_, place) in &stops {
            if facts.whole.contains(name) && !place.num().is_some_and(is_whole) {
                continue;
            }
            let mut at: Point = here.iter().map(|h| (h.0.clone(), real.num(h.1))).collect();
            at.insert(name.clone(), real.value(place, &Point::new())?);
            if limits.iter().all(|c| real.holds(c, &at) == Some(true))
                && let Some(Miss::Apart(at)) = compare(a, b, &at, &mut real)
            {
                return Some(Miss::Apart(at));
            }
        }
        let next = match fits.len() {
            0 => exact(10f64.powf(5.0 * dice.next() - 1.0), name, facts)?,
            n => fits.swap_remove((dice.next() * n as f64) as usize),
        };
        here.insert(name.clone(), next);
    }
    blank
}

fn exact(v: f64, name: &Name, facts: &Facts) -> Option<RBig> {
    if facts.whole.contains(name) {
        return Some(RBig::from(v.round().clamp(-200.0, 200.0) as i64));
    }
    RBig::try_from(v).ok()
}
