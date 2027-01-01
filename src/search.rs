use super::{
    calculus::{line, poly_in},
    clash::clash,
    eval::{join, sign_of},
    expr::{Expr, Name, Num, Sym, expand, int, negate, raw, sqrt, truth},
    gaps::{constant_test, gaps, loses_domain, with_needs},
    range::{EVERY, Range, Tape, number_range},
    real::{Real, is_neg},
    reduce::exact_sign,
    simplify::{Dice, Facts, same},
};
use anyhow::{Result, bail};
use dashu::rational::RBig;
use std::{
    cmp::Ordering,
    collections::{BTreeSet, BinaryHeap},
    time::{Duration, Instant},
};

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Need {
    Above,
    AtLeast,
    Zero,
}

// One condition: the formula is above 0, at least 0, or 0
pub struct Claim {
    pub e: Expr,
    pub need: Need,
    tape: Tape,
}

#[derive(Debug)]
pub enum Found {
    // Proven: no point fits
    Nowhere,
    At(Vec<f64>),
    // Ran out of time or detail near this point
    Stuck(Vec<f64>),
}

impl Claim {
    pub fn new(e: &Expr, letters: &[Name]) -> Result<Claim> {
        let (a, b) = (&e.args()[0], &e.args()[1]);
        let (gap, need) = match e.head() {
            "Less" => (b - a, Need::Above),
            "LessEqual" => (b - a, Need::AtLeast),
            "Equal" => (a - b, Need::Zero),
            _ => bail!("Cannot search with the condition {e}"),
        };
        Ok(Claim {
            tape: Tape::new(&gap, letters)?,
            e: gap,
            need,
        })
    }

    fn fails(&self, r: &Range) -> bool {
        r.empty()
            || match self.need {
                Need::Above => r.hi <= 0.0,
                Need::AtLeast => r.hi < 0.0 || r.hi == 0.0 && r.off,
                Need::Zero => r.lo > 0.0 || r.hi < 0.0 || r.off,
            }
    }

    fn holds(&self, r: &Range) -> bool {
        r.solid
            && !r.empty()
            && match self.need {
                Need::Above => r.lo > 0.0 || r.lo == 0.0 && r.off,
                Need::AtLeast => r.lo >= 0.0,
                Need::Zero => r.lo == 0.0 && r.hi == 0.0,
            }
    }
}

// Every condition, and a second form of the ones where that keeps ranges tight.
// x^4 - 3 x^2 has no known sign far out, while (x^2 - 3) x^2 has
pub fn claims(conditions: &[Expr], letters: &[Name]) -> Result<Vec<Claim>> {
    let mut out = vec![];
    for c in conditions {
        let first = Claim::new(c, letters)?;
        let nested = nest(&expand(&first.e), letters);
        if nested != first.e {
            out.push(Claim {
                tape: Tape::new(&nested, letters)?,
                e: nested,
                need: first.need,
            });
        }
        out.push(first);
    }
    Ok(out)
}

// a x^3 + b x + c as (a x^2 + b) x + c, one letter after the other
fn nest(e: &Expr, letters: &[Name]) -> Expr {
    for l in letters {
        let x = Sym(l.clone());
        let Some(c) = super::calculus::poly_in(e, &x).filter(|c| c.len() > 2) else {
            continue;
        };
        let mut out: Option<Expr> = None;
        let mut gap = 0;
        for part in c.iter().rev() {
            let part = nest(part, letters);
            out = Some(match out {
                None => part,
                Some(old) => {
                    gap += 1;
                    if part.is_zero() {
                        out = Some(old);
                        continue;
                    }
                    let power = raw("Power", vec![x.clone(), int(gap)]);
                    let step = if gap == 1 { x.clone() } else { power };
                    gap = 0;
                    raw("Plus", vec![part, raw("Times", vec![old, step])])
                }
            });
        }
        let out = out.unwrap();
        if gap == 0 {
            return out;
        }
        let step = if gap == 1 {
            x
        } else {
            raw("Power", vec![x, int(gap)])
        };
        return raw("Times", vec![out, step]);
    }
    e.clone()
}

// Splits a condition into cases, where each case is a list of simple conditions that all hold
pub fn cases(e: &Expr) -> Result<Vec<Vec<Expr>>> {
    let out = match e.head() {
        _ if e.is_sym("True") => vec![vec![]],
        _ if e.is_sym("False") => vec![],
        "And" | "List" => {
            let mut out = vec![vec![]];
            for a in e.args() {
                let mut next = vec![];
                for part in cases(a)? {
                    for left in &out {
                        let mut both: Vec<Expr> = left.clone();
                        both.extend(part.clone());
                        next.push(both);
                    }
                }
                out = next;
            }
            out
        }
        "Or" => {
            let mut out = vec![];
            for a in e.args() {
                out.extend(cases(a)?);
            }
            out
        }
        "Implies" => {
            let mut out = cases(&negate(&e.args()[0]))?;
            out.extend(cases(&e.args()[1])?);
            out
        }
        "Not" => {
            let inner = negate(&e.args()[0]);
            if inner.is("Not") {
                bail!("Cannot search with the condition {e}");
            }
            cases(&inner)?
        }
        "Element" if e.args()[1].is_sym("Reals") => vec![vec![]],
        "Element" if e.args()[1].is_sym("Integers") => {
            bail!("Whole numbers are not covered. Use Z3 for those")
        }
        "Unequal" => {
            let (a, b) = (e.args()[0].clone(), e.args()[1].clone());
            vec![
                vec![raw("Less", vec![a.clone(), b.clone()])],
                vec![raw("Less", vec![b, a])],
            ]
        }
        "Less" | "LessEqual" | "Equal" => {
            // A formula with cases in it splits along with them
            match branches(e) {
                Some(all) => {
                    let mut out = vec![];
                    for (part, when) in all {
                        out.extend(cases(&raw("And", vec![when, part]))?);
                    }
                    out
                }
                None => vec![vec![e.clone()]],
            }
        }
        _ => bail!("Cannot search with the condition {e}"),
    };
    if out.len() > 200 {
        bail!("Too many cases. Split the question");
    }
    Ok(out)
}

// What e comes to in each branch of the first Piecewise in it, and when. None if there is none
pub fn branches(e: &Expr) -> Option<Vec<(Expr, Expr)>> {
    let p = first_piecewise(e)?;
    let mut out = vec![];
    let mut before: Vec<Expr> = vec![];
    let mut options: Vec<(Expr, Expr)> = p.args()[0]
        .args()
        .iter()
        .map(|c| (c.args()[0].clone(), c.args()[1].clone()))
        .collect();
    options.push((p.args().get(1).cloned().unwrap_or(int(0)), truth(true)));
    for (value, when) in options {
        let mut all = before.clone();
        all.push(when.clone());
        out.push((e.swap(&p, &value), raw("And", all)));
        before.push(negate(&when));
    }
    Some(out)
}

pub fn first_piecewise(e: &Expr) -> Option<Expr> {
    if e.is("Piecewise") {
        return Some(e.clone());
    }
    e.args().iter().find_map(first_piecewise)
}

// A place in the range. Without an end, small numbers come up far more often than large ones
pub fn place(r: &Range, u: f64) -> f64 {
    let lo = r.lo.max(-1e3f64.max(-2.0 * r.hi.min(1e300)));
    let hi = r.hi.min(1e3f64.max(2.0 * lo.abs()));
    let lo = lo.max(hi - 2e3f64.max(4.0 * hi.abs()));
    if r.lo.is_finite() && r.hi.is_finite() {
        return r.lo + (r.hi - r.lo) * u;
    }
    let w = 2.0 * u - 1.0;
    let near = if r.lo.is_finite() {
        r.lo + (u * 7.0).exp_m1() * 0.5
    } else if r.hi.is_finite() {
        r.hi - (u * 7.0).exp_m1() * 0.5
    } else {
        w.signum() * (w.abs() * 7.0).exp_m1() * 0.5
    };
    near.clamp(lo, hi)
}

struct Item {
    best: f64,
    age: u64,
    at: Vec<Range>,
}

impl PartialEq for Item {
    fn eq(&self, other: &Item) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}
impl Eq for Item {}
impl PartialOrd for Item {
    fn partial_cmp(&self, other: &Item) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for Item {
    fn cmp(&self, other: &Item) -> Ordering {
        // The most promising box first, and the newest among equals
        self.best
            .total_cmp(&other.best)
            .then(self.age.cmp(&other.age))
    }
}

pub struct Search<'a> {
    pub claims: &'a [Claim],
    pub letters: &'a [Name],
    pub boxes: Vec<Range>,
    pub time: Duration,
}

// The lowest and highest end of a range given as parts that stay above 0, such as x and 1 - x.
// Each end says whether it is itself left out. None when a part is no plain limit on x
pub type End = Option<(Expr, bool)>;

pub fn ends(above: &[(Expr, bool)], x: &Expr) -> Option<[End; 2]> {
    let mut out = [None, None];
    for (f, strict) in above {
        let slope = line(f, x)?;
        let Num(n) = &slope else { return None };
        if n.is_zero() {
            return None;
        }
        let low = *n > RBig::ZERO;
        let end = -f.swap(x, &int(0)) / &slope;
        let side = &mut out[usize::from(!low)];
        // Of two limits on one side the tighter one counts
        if let Some((old, left_out)) = side {
            let more = sign_of(&(&end - &*old))?;
            if more == 0 {
                *left_out |= *strict;
                continue;
            }
            if (more > 0) != low {
                continue;
            }
        }
        *side = Some((end, *strict));
    }
    Some(out)
}

// Plain limits such as 0 <= x <= 1 give the starting box
pub fn starting_box(conditions: &[Expr], letters: &[Name]) -> Result<Vec<Range>> {
    let mut out = vec![EVERY; letters.len()];
    for c in conditions {
        let e = match c.head() {
            "Less" | "LessEqual" => expand(&(&c.args()[1] - &c.args()[0])),
            _ => continue,
        };
        let used: Vec<Name> = e.letters().into_iter().collect();
        let [x] = &used[..] else { continue };
        let i = letters.iter().position(|l| l == x).unwrap();
        let letter = Sym(x.clone());
        let Some(slope) = line(&e, &letter) else {
            continue;
        };
        let Num(n) = &slope else { continue };
        if n.is_zero() {
            continue;
        }
        let edge = number_range(&(-e.swap(&letter, &int(0)) / &slope))?;
        if *n > RBig::ZERO {
            if edge.lo > out[i].lo {
                out[i].lo = edge.lo;
            }
        } else if edge.hi < out[i].hi {
            out[i].hi = edge.hi;
        }
        if c.is("Less") && edge.lo == 0.0 && edge.hi == 0.0 {
            // 0 itself is left out, so 1/x and Log[x] have a value on the whole box
            out[i].off = true;
        }
    }
    for r in &mut out {
        r.off |= r.lo > 0.0 || r.hi < 0.0;
    }
    Ok(out)
}

// Takes away what no point of the box can reach. False when nothing is left
pub fn cut(claims: &[Claim], at: &mut [Range], seen: &mut Vec<Range>) -> bool {
    for c in claims {
        let r = c.tape.run(at, seen);
        if c.fails(&r) {
            return false;
        }
        let want = match c.need {
            Need::Zero => Range::point(0.0),
            _ => Range {
                lo: 0.0,
                hi: f64::INFINITY,
                solid: true,
                off: false,
            },
        };
        if !c.tape.narrow(want, at, seen) {
            return false;
        }
    }
    true
}

// How far one letter reaches where g is 0 or more. Takes the square of every other letter out first,
// so 1 - x^2 - x y - y^2 keeps x within 2/Sqrt[3] of 0. None unless it is such a hill
fn reach(g: &Expr, keep: &Name) -> Option<Range> {
    let mut e = g.clone();
    loop {
        let other = e.letters().into_iter().find(|l| l != keep);
        let c = poly_in(&e, &Sym(other.clone().unwrap_or(keep.clone())))?;
        let [low, middle, top] = &c[..] else {
            return None;
        };
        if Facts::default().sign(top) != (-1, -1) {
            return None;
        }
        // The highest it gets in this letter
        let high = low - middle * middle / (int(4) * top);
        if other.is_some() {
            e = high;
            continue;
        }
        let center = number_range(&(-middle / (int(2) * top))).ok()?;
        let half = number_range(&sqrt(-high / top)).ok()?;
        return Some(center.add(Range {
            lo: -half.hi,
            hi: half.hi,
            ..EVERY
        }));
    }
}

// The starting box less what the conditions rule out. x^2 + y^2 <= 1 leaves -1 to 1 for each
pub fn tight_box(conditions: &[Expr], letters: &[Name]) -> Result<Vec<Range>> {
    let mut out = starting_box(conditions, letters)?;
    for c in conditions {
        let gap = &c.args()[1] - &c.args()[0];
        let used = gap.letters();
        for (r, l) in out.iter_mut().zip(letters) {
            if !used.contains(l) {
                continue;
            }
            let mut hill = reach(&gap, l);
            if c.is("Equal") {
                hill = hill.or_else(|| reach(&-&gap, l));
            }
            if let Some(hill) = hill {
                r.lo = r.lo.max(hill.lo);
                r.hi = r.hi.min(hill.hi);
                r.off |= r.lo > 0.0 || r.hi < 0.0;
            }
        }
    }
    let claims = claims(conditions, letters)?;
    let mut seen = vec![];
    for _ in 0..20 {
        let before = out.clone();
        if !cut(&claims, &mut out, &mut seen) || out == before {
            return Ok(before);
        }
    }
    Ok(out)
}

impl Search<'_> {
    fn fits(&self, at: &[f64], seen: &mut Vec<Range>) -> bool {
        let p: Vec<Range> = at.iter().map(|x| Range::point(*x)).collect();
        self.claims.iter().all(|c| c.holds(&c.tape.run(&p, seen)))
    }

    // How far the worst condition is from holding. Above 0 means they all hold
    fn worst(&self, at: &[f64], seen: &mut Vec<f64>) -> f64 {
        let mut out = f64::INFINITY;
        for c in self.claims {
            let v = c.tape.steps(at, seen, |x| x);
            let v = if c.need == Need::Zero { -v.abs() } else { v };
            if v.is_nan() {
                return f64::NEG_INFINITY;
            }
            out = out.min(v);
        }
        out
    }

    // Most points worth finding are easy to find
    fn quick(&self) -> Option<Vec<f64>> {
        let n = self.letters.len();
        let mut dice = Dice(0x2545_F491_4F6C_DD1D);
        let (mut nums, mut seen) = (vec![], vec![]);
        let mut best: Option<(f64, Vec<f64>)> = None;
        for k in 0..800 {
            let mut at: Vec<f64> = (0..n)
                .map(|i| place(&self.boxes[i], if k == 0 { 0.5 } else { dice.next() }))
                .collect();
            // A jump can break a claim at an end of the range or a whole number and nowhere else
            if k % 2 == 1 {
                for (x, r) in at.iter_mut().zip(&self.boxes) {
                    let spots = [r.lo, r.hi, 0.0, x.round(), *x, *x];
                    let spot = spots[(dice.next() * 6.0) as usize];
                    if spot.is_finite() && r.lo <= spot && spot <= r.hi {
                        *x = spot;
                    }
                }
            }
            let v = self.worst(&at, &mut nums);
            if v >= 0.0 && self.fits(&at, &mut seen) {
                return Some(at);
            }
            if best.as_ref().is_none_or(|b| v > b.0) {
                best = Some((v, at));
            }
        }
        // Walk the best one uphill, one letter at a time
        let (mut v, mut at) = best?;
        let mut step: Vec<f64> = (0..n)
            .map(|i| {
                let w = self.boxes[i].width();
                if w.is_finite() {
                    w / 4.0
                } else {
                    1.0 + at[i].abs()
                }
            })
            .collect();
        for _ in 0..80 {
            let mut moved = false;
            for i in 0..n {
                for sign in [1.0, -1.0] {
                    let mut next = at.clone();
                    next[i] = (at[i] + sign * step[i]).clamp(self.boxes[i].lo, self.boxes[i].hi);
                    let w = self.worst(&next, &mut nums);
                    if w > v {
                        (v, at) = (w, next);
                        moved = true;
                        // A point that fits can be far away, as in y >= x^2 with x above 10^5
                        step[i] *= 2.0;
                        if v >= 0.0 && self.fits(&at, &mut seen) {
                            return Some(at);
                        }
                    }
                }
            }
            if !moved {
                step.iter_mut().for_each(|s| *s /= 2.5);
            }
        }
        None
    }

    pub fn run(&self) -> Found {
        if self.boxes.iter().any(|r| r.empty()) {
            return Found::Nowhere;
        }
        if let Some(at) = self.quick() {
            return Found::At(at);
        }
        let stop = Instant::now() + self.time;
        let n = self.letters.len();
        let mut heap = BinaryHeap::from([Item {
            best: f64::INFINITY,
            age: 0,
            at: self.boxes.clone(),
        }]);
        let mut stuck: Option<Vec<f64>> = None;
        let mut stuck_count = 0;
        let (mut seen, mut slots) = (vec![], vec![]);
        let mut age = 0;
        'next: while let Some(item) = heap.pop() {
            age += 1;
            if age % 256 == 0 && Instant::now() > stop {
                return Found::Stuck(item.at.iter().map(|r| r.middle()).collect());
            }
            let mut at = item.at;
            for _ in 0..2 {
                if !cut(self.claims, &mut at, &mut seen) {
                    continue 'next;
                }
            }
            let middle: Vec<f64> = at.iter().map(|r| r.middle()).collect();
            let center: Vec<Range> = middle.iter().map(|x| Range::point(*x)).collect();
            let mut pull = vec![0.0f64; n];
            let mut best = f64::INFINITY;
            let mut all = true;
            for c in self.claims {
                let r = c.tape.run(&at, &mut seen);
                if c.fails(&r) {
                    continue 'next;
                }
                let mut top = r.hi;
                let sure = c.holds(&r);
                if !sure && let Some(s) = c.tape.slopes(&seen, n) {
                    // From the middle, the value moves by at most slope times distance
                    let mut near = c.tape.run(&center, &mut slots);
                    if near.solid {
                        for i in 0..n {
                            let away = Range {
                                off: false,
                                ..at[i].add(center[i].neg())
                            };
                            near = near.add(s[i].mul(away));
                            let w = at[i].width();
                            if w > 0.0 {
                                pull[i] = pull[i].max(s[i].lo.abs().max(s[i].hi.abs()) * w);
                            }
                        }
                        near.off = near.lo > 0.0 || near.hi < 0.0;
                        if c.fails(&near) {
                            continue 'next;
                        }
                        top = top.min(near.hi);
                        // Where it only rises or only falls, the far edge holds the top
                        if c.need != Need::Zero {
                            let mut edge = at.clone();
                            let (mut open, mut below) = (false, false);
                            for i in 0..n {
                                let far = if s[i].lo >= 0.0 {
                                    at[i].hi
                                } else if s[i].hi <= 0.0 {
                                    at[i].lo
                                } else {
                                    continue;
                                };
                                edge[i] = Range {
                                    solid: true,
                                    off: at[i].off,
                                    lo: far,
                                    hi: far,
                                };
                                if far == 0.0 && at[i].off {
                                    open = true;
                                    below |= s[i].lo > 0.0 || s[i].hi < 0.0;
                                }
                            }
                            if edge != at {
                                let mut r = c.tape.run(&edge, &mut slots);
                                // With x > 0 the edge at 0 is left out. The formula stays below what it has
                                // there only if it really moves with x
                                if open {
                                    r.off = below || r.lo > 0.0 || r.hi < 0.0;
                                }
                                if r.solid && c.fails(&r) {
                                    continue 'next;
                                }
                            }
                        }
                    }
                }
                all &= sure;
                if !sure {
                    best = best.min(top);
                }
            }
            if all || self.fits(&middle, &mut seen) {
                return Found::At(middle);
            }
            // Split where it matters most
            let mut cut = None;
            let mut most = 0.0;
            for i in 0..n {
                let (w, size) = (at[i].width(), at[i].lo.abs().max(at[i].hi.abs()));
                if w.is_finite() && w <= size * 1e-13 || w < 1e-300 {
                    continue;
                }
                let start = self.boxes[i].width();
                let share = if w == f64::INFINITY {
                    f64::INFINITY
                } else if pull.iter().any(|p| *p > 0.0) {
                    pull[i] + 1e-300
                } else if start.is_finite() {
                    w / start
                } else {
                    w / (1.0 + size)
                };
                if share > most {
                    most = share;
                    cut = Some(i);
                }
            }
            // A range such as 0 to 10^-12 needs boxes far smaller than 1
            let small = (0..n).all(|i| {
                let w = at[i].width();
                let whole = self.boxes[i].width().min(1.0);
                w.is_finite() && w <= 1e-11 * (whole + at[i].lo.abs().max(at[i].hi.abs()))
            });
            let Some(i) = cut.filter(|_| !small) else {
                stuck.get_or_insert(middle);
                stuck_count += 1;
                // A true example can still turn up elsewhere
                if stuck_count > 200 {
                    break;
                }
                continue;
            };
            let m = middle[i];
            for half in [(at[i].lo, m), (m, at[i].hi)] {
                let mut next = at.clone();
                next[i] = Range {
                    lo: half.0,
                    hi: half.1,
                    solid: true,
                    off: at[i].off || half.0 > 0.0 || half.1 < 0.0,
                };
                age += 1;
                heap.push(Item {
                    best,
                    age,
                    at: next,
                });
            }
        }
        match stuck {
            Some(at) => Found::Stuck(at),
            None => Found::Nowhere,
        }
    }
}

// Shorter numbers that still fit
pub fn neat(search: &Search, at: &[f64]) -> Vec<f64> {
    let mut out = at.to_vec();
    let mut seen = vec![];
    for i in 0..out.len() {
        // The first digit of a number such as 3.2 10^-12 comes late
        let late = if out[i] == 0.0 {
            0
        } else {
            (-out[i].abs().log10().floor()).clamp(0.0, 290.0) as i32
        };
        for digits in (0..12).chain(late.max(12)..late + 12) {
            let scale = 10f64.powi(digits);
            let mut next = out.clone();
            next[i] = (out[i] * scale).round() / scale;
            if search.fits(&next, &mut seen) {
                out = next;
                break;
            }
        }
    }
    out
}

pub enum Answer {
    // How it was proven
    No(&'static str),
    Yes(Vec<(Name, RBig)>),
    Unsure(Vec<(Name, f64)>),
}

// A comparison between two sides that are always equal is settled wherever both have a value
fn level(e: &Expr, facts: &Facts) -> Expr {
    let args = e.args();
    match e.head() {
        head @ ("And" | "Or") => join(head, args.iter().map(|a| level(a, facts)).collect()),
        "Less" | "Unequal" if same(&args[0], &args[1], facts) => truth(false),
        "LessEqual" | "Equal" if same(&args[0], &args[1], facts) => match gaps(e) {
            Some(all) => join("And", all.iter().map(negate).collect()),
            None => e.clone(),
        },
        // A branch or a subtraction can cancel a shared pole. The tape checks all other gaps.
        "Less" | "LessEqual" | "Equal" | "Unequal"
            if e.has_head(&["Piecewise"]) || loses_domain(e, &(&args[1] - &args[0])) =>
        {
            with_needs(e).unwrap_or_else(|| e.clone())
        }
        _ => e.clone(),
    }
}

fn fits_exactly(conditions: &[Expr], at: &[(Name, RBig)]) -> bool {
    let pairs: Vec<_> = at
        .iter()
        .map(|(n, x)| (Sym(n.clone()), Num(x.clone())))
        .collect();
    conditions.iter().all(|c| {
        let Some(open) = gaps(c) else { return false };
        if open
            .iter()
            .any(|g| constant_test(&g.swap_all(&pairs)) != Some(false))
        {
            return false;
        }
        let gap = (&c.args()[1] - &c.args()[0]).swap_all(&pairs);
        match exact_sign(&gap) {
            Some(1) => !c.is("Equal"),
            Some(0) => !c.is("Less"),
            _ => false,
        }
    })
}

// A claim that only fails where it touches its limit mostly does so at a simple number close to where the
// search got stuck. Rounding hides that. Exact numbers show it
fn touches(conditions: &[Expr], letters: &[Name], stuck: &[f64]) -> Option<Vec<(Name, RBig)>> {
    for near in [1e-9, 1e-6, 1e-3] {
        let mut at = vec![];
        for (n, x) in letters.iter().zip(stuck) {
            // A letter that ran off this far has no limit and doesn't matter much
            let x = if x.abs() > 1e15 { x.signum() } else { *x };
            let room = near * (1.0 + x.abs());
            let (lo, hi) = (RBig::try_from(x - room), RBig::try_from(x + room));
            at.push((n.clone(), RBig::simplest_in(lo.ok()?, hi.ok()?)));
        }
        if fits_exactly(conditions, &at) {
            return Some(at);
        }
    }
    None
}

const SEARCHED: &str = "the whole range was searched with safe rounding";
const COVERED: &str = "exact algebra and a search with safe rounding cover the whole range";

// Is there a point where the condition holds?
pub fn exists(e: &Expr, facts: &Facts, seconds: f64) -> Result<Answer> {
    let mut unsure = None;
    let mut how = None;
    let mut full = facts.condition();
    full.push(level(e, facts));
    let all = cases(&raw("And", full))?;
    let share = Duration::from_secs_f64(seconds / all.len().max(1) as f64);
    for case in all {
        let mut letters = BTreeSet::new();
        let mut open = vec![];
        let mut never = false;
        for c in &case {
            let l = c.letters();
            if l.is_empty() {
                // Plain numbers settle at once
                match constant_test(c) {
                    Some(true) => {}
                    Some(false) => never = true,
                    None => bail!("It is not settled whether {c}"),
                }
                continue;
            }
            letters.extend(l);
            open.push(c.clone());
        }
        if never {
            continue;
        }
        let letters: Vec<Name> = letters.into_iter().collect();
        let claims = claims(&open, &letters)?;
        let mut search = Search {
            claims: &claims,
            letters: &letters,
            boxes: tight_box(&open, &letters)?,
            time: share.min(Duration::from_millis(200)),
        };
        how.get_or_insert(SEARCHED);
        let mut found = search.run();
        if let Found::Stuck(at) = &found {
            if let Some(at) = touches(&open, &letters, at) {
                return Ok(Answer::Yes(at));
            }
            // More time is no help to a claim that touches its limit
            if clash(&open, Instant::now() + share.min(Duration::from_secs(2))) {
                how = Some(COVERED);
                continue;
            }
            if search.time < share {
                search.time = share;
                found = search.run();
            }
        }
        match found {
            Found::Nowhere => {}
            Found::At(at) => {
                let at = neat(&search, &at);
                // The shortest decimal can be on the wrong side of an exact boundary.
                let mut exact = vec![];
                let mut short = vec![];
                for (name, x) in letters.iter().zip(at) {
                    let n = RBig::try_from(x)?;
                    let decimal =
                        RBig::from_str_decimal(&x.to_string()).unwrap_or_else(|_| n.clone());
                    exact.push((name.clone(), n));
                    short.push((name.clone(), decimal));
                }
                if short != exact && fits_exactly(&open, &short) {
                    return Ok(Answer::Yes(short));
                }
                return Ok(Answer::Yes(exact));
            }
            Found::Stuck(at) => {
                if let Some(at) = touches(&open, &letters, &at) {
                    return Ok(Answer::Yes(at));
                }
                unsure.get_or_insert(letters.iter().cloned().zip(at).collect());
            }
        }
    }
    Ok(match unsure {
        Some(at) => Answer::Unsure(at),
        None => Answer::No(how.unwrap_or("the conditions rule out every case")),
    })
}

pub fn value_at(e: &Expr, at: &[(Name, f64)]) -> Option<f64> {
    let mut real = Real::new(300);
    let p = at
        .iter()
        .map(|(n, x)| (n.clone(), real.float(*x)))
        .collect();
    let v = real.value(e, &p)?;
    let x = v.to_f64().value();
    Some(if is_neg(&v) && x == 0.0 { -0.0 } else { x })
}
