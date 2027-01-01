use super::{
    calculus::{diff, limit, line, poly_in},
    eval::{near_limit, plain_number, sign_of},
    expr::{Expr, Name, Num, Sym, add, call, exp, expand, int, list, mul, negate, raw, sym},
    gaps::{by_cases, constant_test, gaps, may_dip, never, patchy, with_needs},
    name::{self, Known},
    real::{Big, Point, Real, beyond, is_neg, is_zero, plain, settled, size},
    search::{
        Claim, End, Found, Need, Search, branches, cases, claims, ends, place, starting_box,
        tight_box,
    },
    simplify::{
        Dice, Facts, Verdict, is_zero_expr, multiple, parts, settle_on, simplify, solve_numbers,
        weight,
    },
    turns::{Cut, Turns},
    walk::walk_down,
};
use dashu::rational::RBig;
use std::{
    collections::BTreeSet,
    f64::consts::LOG10_2,
    time::{Duration, Instant},
};

// How far off a curve such as x^2 + y^2 == 1 a rough point may lie
const SOFT: f64 = 1e-6;
const NO_PLACE: &str = "The place of the lowest value has no plain number";
const NO_ORDER: &str = "The lowest values are too large or too close to 0 to compare. Ask for the lowest logarithm instead";
const FITS: &str = "the point fits every condition";
const NEVER_THERE: &str = "it gets as close to this as you like but never there, since a strict limit leaves the point itself out";

pub struct Least {
    pub value: Expr,
    // None when it is too large or too small to write out
    number: Option<Big>,
    pub at: Vec<Expr>,
    // Some of the numbers are rounded
    pub rounded: bool,
    pub notes: Vec<String>,
    below: Below,
    // The point itself fits. Some values are only come close to
    reached: bool,
}

impl Least {
    // Is it known that nothing that fits is lower?
    pub fn sure(&self) -> bool {
        self.below != Below::Unsure
    }
}

// What is known about lower values
#[derive(Clone, Copy, PartialEq)]
enum Below {
    // Every point that fits has this value
    Same,
    // Nothing that fits is lower by more than this
    By(f64),
    Unsure,
}

fn endless(vars: &[Expr], note: String) -> Least {
    Least {
        value: -sym("Infinity"),
        number: None,
        at: vec![sym("Indeterminate"); vars.len()],
        rounded: false,
        notes: vec![note],
        below: Below::By(0.0),
        reached: false,
    }
}

// A point worked out to many digits
struct Exact {
    x: Vec<Big>,
    value: Big,
    // The conditions it rests on, and how hard each one pulls
    active: Vec<Expr>,
    pulls: Vec<Big>,
    digits: usize,
    // Why some other point may be the lowest instead, by less than the digits show
    doubt: Option<&'static str>,
}

struct Problem {
    f: Expr,
    conditions: Vec<Expr>,
    letters: Vec<Name>,
    // What 1 stands for in each letter. The search is at its best with numbers near 1
    units: Vec<RBig>,
    // Points that fit, lowest first
    tries: Vec<(Vec<f64>, Big)>,
    // Letters removed by an equation, with what they equal
    gone: Vec<(Expr, Expr)>,
    seconds: f64,
}

pub fn minimize(
    f: &Expr,
    when: &Expr,
    vars: &[Expr],
    facts: &Facts,
    seconds: f64,
) -> Result<Least, String> {
    let mut all = facts.condition();
    // Rebuilding a case can turn x/x into 1 before the search sees the hole.
    all.push(with_needs(when).unwrap_or_else(|| when.clone()));
    let known = facts.with(when);
    for gap in gaps(f).unwrap_or_default() {
        if !never(&gap, &known) {
            let need = negate(&gap);
            if !all.contains(&need) {
                all.push(need);
            }
        }
    }
    let when = raw("And", all);
    // Each branch of Max, Abs or If is smooth by itself, which makes a proof far easier
    let mut parts = vec![];
    split(&by_cases(f), &when, &mut parts);
    let whole = [(f.clone(), when)];
    if !(2..=24).contains(&parts.len()) {
        return lowest_of(&whole, vars, seconds);
    }
    let split = lowest_of(&parts, vars, seconds / 2.0);
    if f.has_head(&["Piecewise"]) || split.as_ref().is_ok_and(Least::sure) {
        return split;
    }
    match (split, lowest_of(&whole, vars, seconds / 2.0)) {
        (Ok(a), Ok(b)) => lower(a, b).ok_or(NO_ORDER.into()),
        (Ok(a), _) | (_, Ok(a)) => Ok(a),
        (Err(e), _) => Err(e),
    }
}

fn split(f: &Expr, when: &Expr, out: &mut Vec<(Expr, Expr)>) {
    let Some(all) = branches(f) else {
        out.push((f.clone(), when.clone()));
        return;
    };
    for (g, also) in all {
        split(&g, &raw("And", vec![when.clone(), also]), out);
    }
}

fn close(a: &Big, b: &Big) -> bool {
    let gap = a - b;
    is_zero(&gap) || size(&gap) < size(a) - 150
}

fn number(e: &Expr, digits: usize) -> Result<Option<Big>, String> {
    let at = Point::new();
    let out = settled(e, &at, digits);
    if out.is_none() && !beyond(e, &at) {
        return Err("The formula has no value there".into());
    }
    Ok(out)
}

// Does the first value lie above the second (1), below it (-1) or as close as the digits show (0)?
fn order(a: &Least, b: &Least) -> Option<i32> {
    if let (Some(x), Some(y)) = (&a.number, &b.number) {
        return Some(if !close(x, y) {
            if is_neg(&(x - y)) { -1 } else { 1 }
        } else if a.rounded || b.rounded {
            0
        } else {
            // Tanh[154] and Tanh[329] only differ far down
            sign_of(&(&a.value - &b.value))?
        });
    }
    // The logarithms of E^-(10^13) and E^-(10^14) are plain numbers
    let (p, q) = (sign_of(&a.value)?, sign_of(&b.value)?);
    if p != q || p == 0 {
        return Some((p - q).signum());
    }
    let log = |e: &Expr| simplify(&call("Log", vec![int(p.into()) * e]), &Facts::default());
    Some(p * sign_of(&(log(&a.value) - log(&b.value)))?)
}

// The lower of two places, with what that says about anything lower still
fn pick(old: Option<Least>, new: Least) -> Option<Least> {
    let Some(old) = old else { return Some(new) };
    let mut below = match (old.below, new.below) {
        (Below::Unsure, _) | (_, Below::Unsure) => {
            return lower(old, new).map(|mut best| {
                best.below = Below::Unsure;
                best
            });
        }
        (Below::By(a), Below::By(b)) => a.max(b),
        (Below::By(s), _) | (_, Below::By(s)) => s,
        _ => 0.0,
    };
    // Two that look the same may still differ far down
    let same = || is_zero_expr(&(&old.value - &new.value), &Facts::default());
    if order(&old, &new)? == 0 && !matches!(same(), Verdict::Proven) {
        let size = old.number.as_ref().map_or(0.0, |n| plain(n).abs());
        below = below.max(1e-40 * size).max(f64::MIN_POSITIVE);
    }
    let mut best = lower(old, new)?;
    best.below = Below::By(below);
    Some(best)
}

fn lower(a: Least, b: Least) -> Option<Least> {
    let second = match order(&a, &b)? {
        0 => b.reached && !a.reached,
        way => way > 0,
    };
    Some(if second { b } else { a })
}

// The lowest value over several formulas, each with its own conditions
fn lowest_of(parts: &[(Expr, Expr)], vars: &[Expr], seconds: f64) -> Result<Least, String> {
    let mut todo = vec![];
    for (f, when) in parts {
        // Sqrt[x] keeps x at 0 or above, and that edge can be the lowest point
        let known = Facts::default().with(when);
        let both = list(vec![f.clone(), when.clone()]);
        if let Some(why) = patchy(&both, &|p| may_dip(p, &known)) {
            return Err(why);
        }
        // A formula that comes to one number everywhere, whether or not it looks like it
        let flat = simplify(f, &known);
        let f = if flat.letters().is_empty() {
            flat
        } else {
            f.clone()
        };
        for case in cases(when).map_err(|e| e.to_string())? {
            todo.push((f.clone(), case));
        }
    }
    let share = seconds / todo.len().max(1) as f64;
    let mut found = vec![];
    for (f, case) in &todo {
        let Some(least) = one_case(f, case, vars, share)? else {
            continue;
        };
        if least.value.infinite() {
            return Ok(least);
        }
        found.push(least);
    }
    let mut found = found.into_iter();
    let mut best = found.next().ok_or("No point fits the conditions")?;
    for l in found {
        best = pick(Some(best), l).ok_or(NO_ORDER)?;
    }
    best.notes.extend(match best.below {
        Below::Same => Some("Proven: the formula has this value at every point that fits.".into()),
        Below::By(0.0) => Some("Proven: nothing that fits is lower.".into()),
        Below::By(f64::INFINITY) => Some(
            "Proven: nothing that fits is lower by more than the rounding of numbers this large."
                .into(),
        ),
        Below::By(s) => Some(format!(
            "Proven: nothing that fits is lower by more than {}.",
            super::simplify::short(s)
        )),
        Below::Unsure => None,
    });
    Ok(best)
}

// How far the right side lies above the left
pub fn gap(c: &Expr) -> Expr {
    expand(&(&c.args()[1] - &c.args()[0]))
}

// x >= 1 and 2 x >= 2 are one condition, and x >= y with y >= x means x == y. None when nothing fits
fn pair_up(conditions: Vec<Expr>) -> Option<Vec<Expr>> {
    let mut out: Vec<(Expr, Expr)> = vec![];
    'next: for c in conditions {
        let gap = gap(&c);
        for (old, amount) in &mut out {
            let Some(n) = multiple(&gap, amount) else {
                continue;
            };
            let strict = old.is("Less") || c.is("Less");
            if old.is("Equal") || c.is("Equal") || n < RBig::ZERO {
                if strict {
                    return None;
                }
                *old = raw("Equal", vec![amount.clone(), int(0)]);
            } else if strict {
                *old = raw("Less", old.args().to_vec());
            }
            continue 'next;
        }
        out.push((c, gap));
    }
    Some(out.into_iter().map(|o| o.0).collect())
}

fn one_case(f: &Expr, case: &[Expr], vars: &[Expr], seconds: f64) -> Result<Option<Least>, String> {
    let mut p = Problem {
        f: f.clone(),
        conditions: case.to_vec(),
        letters: vec![],
        units: vec![],
        tries: vec![],
        gone: vec![],
        seconds,
    };
    if !p.tidy(vars)? {
        return Ok(None);
    }
    let mut letters = BTreeSet::new();
    letters.extend(p.f.letters());
    for c in &p.conditions {
        letters.extend(c.letters());
    }
    for l in &letters {
        if !vars.contains(&Sym(l.clone())) {
            return Err(format!(
                "Give {l} a number first, or list it among the letters to change"
            ));
        }
    }
    p.letters = letters.into_iter().collect();
    // What has no letter in it only moves the value
    let (moving, fixed): (Vec<Expr>, Vec<Expr>) =
        p.f.terms()
            .into_iter()
            .partition(|t| !t.letters().is_empty());
    let fixed = add(fixed);
    if !moving.is_empty() {
        p.f = add(moving);
    }
    let least = match p.split_up() {
        Some((times, groups)) => p.lowest_each(times, groups, vars)?,
        None => p.lowest_whole(vars)?,
    };
    let Some(mut least) = least else {
        return Ok(None);
    };
    if least.value.infinite() {
        return Ok(Some(least));
    }
    if !p.f.letters().is_empty() && !fixed.is_zero() {
        let more = number(&fixed, 120)?;
        least.number = least.number.zip(more).map(|(a, b)| a + b);
        least.value = least.value + fixed;
    }
    least.value = simplify(&least.value, &Facts::default());
    // The digits of 1 and Tanh[329] cancel, so what is exact is worked out as a whole
    if !least.rounded {
        least.number = number(&least.value, 120)?;
    }
    Ok(Some(least))
}

// How much lower the whole can be, from what is known about each part
fn below_all(product: bool, front: Option<Big>, found: &[Least]) -> Below {
    if found.iter().any(|l| l.below == Below::Unsure) {
        return Below::Unsure;
    }
    if found.iter().all(|l| l.below == Below::Same) {
        return Below::Same;
    }
    let room = |l: &Least| match l.below {
        Below::By(s) => s,
        _ => 0.0,
    };
    let most: f64 = found.iter().map(room).sum();
    if !product || most == 0.0 {
        return Below::By(most);
    }
    let numbers: Option<Vec<f64>> = found.iter().map(|l| l.number.as_ref().map(plain)).collect();
    let (Some(times), Some(numbers)) = (front.map(|n| plain(&n)), numbers) else {
        return Below::Unsure;
    };
    let (mut here, mut there) = (times, times);
    for (l, n) in found.iter().zip(numbers) {
        here *= n;
        there *= (if times < 0.0 {
            n + room(l)
        } else {
            n - room(l)
        })
        .max(0.0);
    }
    // A little more for the rounding of these few steps
    let gap = (here - there) * 1.001 + 1e-12 * here.abs();
    Below::By(gap.max(f64::MIN_POSITIVE))
}

// Parts of a formula that share letters, with the conditions on those letters
struct Group {
    parts: Vec<Expr>,
    conditions: Vec<Expr>,
    letters: BTreeSet<Name>,
}

fn groups(parts: Vec<Expr>, conditions: &[Expr]) -> Vec<Group> {
    let parts = parts.into_iter().map(|e| Group {
        letters: e.letters(),
        parts: vec![e],
        conditions: vec![],
    });
    let conditions = conditions.iter().map(|e| Group {
        letters: e.letters(),
        parts: vec![],
        conditions: vec![e.clone()],
    });
    let mut out: Vec<Group> = vec![];
    for mut new in parts.chain(conditions) {
        let (mine, rest): (Vec<Group>, _) = out
            .into_iter()
            .partition(|g| !g.letters.is_disjoint(&new.letters));
        for g in mine {
            new.parts.extend(g.parts);
            new.conditions.extend(g.conditions);
            new.letters.extend(g.letters);
        }
        out = rest;
        out.push(new);
    }
    out
}

// Is it never below 0? Takes the square of one letter after the other out of it
fn all_squares(e: &Expr, letters: &[Name]) -> bool {
    let facts = Facts::default();
    if letters.is_empty() {
        return facts.sign(&simplify(e, &facts)).0 >= 0;
    }
    for (i, l) in letters.iter().enumerate() {
        let Some(c) = poly_in(e, &Sym(l.clone())) else {
            return false;
        };
        let part = |k: usize| c.get(k).cloned().unwrap_or(int(0));
        let (low, middle, top) = (part(0), part(1), simplify(&part(2), &facts));
        if c.len() > 3 || !top.letters().is_empty() {
            continue;
        }
        let left = match facts.sign(&top) {
            (1, 1) => low - &middle * &middle / (int(4) * top),
            (0, 0) if simplify(&middle, &facts).is_zero() => low,
            _ => return false,
        };
        let mut rest = letters.to_vec();
        rest.remove(i);
        return all_squares(&left, &rest);
    }
    false
}

// The usual size of these numbers as a power of ten, when they are far from 1
fn far_from_one(sizes: &[isize]) -> Option<RBig> {
    let middle = *sizes.get(sizes.len() / 2)?;
    if !(10..200_000).contains(&middle.abs()) {
        return None;
    }
    Some(name::ten((middle as f64 * LOG10_2).round() as i64))
}

impl Problem {
    // A sum of parts that share no letter is lowest where each part is.
    // So is a product of parts that are never below 0. What stands in front of it comes first, and a sum has none
    fn split_up(&self) -> Option<(Option<Expr>, Vec<Group>)> {
        if self.f.letters().is_empty() {
            return None;
        }
        let sum = groups(self.f.terms(), &self.conditions);
        if sum.len() > 1 {
            return Some((None, sum));
        }
        // E^(x + y) is E^x E^y
        let mut factors = vec![];
        for e in self.f.factors() {
            match e.base_power() {
                (base, k) if base.is_sym("E") => factors.extend(k.terms().into_iter().map(exp)),
                _ => factors.push(e),
            }
        }
        let (moving, fixed): (Vec<Expr>, Vec<Expr>) =
            factors.into_iter().partition(|e| !e.letters().is_empty());
        let mut times = mul(fixed);
        let mut all = groups(moving, &self.conditions);
        if all.len() < 2 || sign_of(&times)? == 0 {
            return None;
        }
        let known = Facts::default().with(&raw("And", self.conditions.clone()));
        for g in &mut all {
            let sign = known.sign(&mul(g.parts.clone()));
            if sign.1 <= 0 {
                g.parts.push(int(-1));
                times = -times;
            } else if sign.0 < 0 {
                return None;
            }
        }
        Some((Some(times), all))
    }

    fn lowest_each(
        &mut self,
        times: Option<Expr>,
        groups: Vec<Group>,
        vars: &[Expr],
    ) -> Result<Option<Least>, String> {
        let facts = Facts::default();
        // -2 times a product is lowest where the product is highest
        let up = times.as_ref().is_some_and(|n| sign_of(n) == Some(-1));
        let share = self.seconds / groups.len() as f64;
        let mut domains = vec![];
        let mut found = vec![];
        for g in groups {
            let part = if times.is_some() {
                mul(g.parts)
            } else {
                add(g.parts)
            };
            let part = if up { -part } else { part };
            let letters: Vec<Expr> = g.letters.into_iter().map(Sym).collect();
            let Some(mut l) = one_case(&part, &g.conditions, &letters, share)? else {
                return Ok(None);
            };
            if l.value.infinite() && times.is_some() {
                return self.lowest_whole(vars);
            }
            if up {
                l.value = -l.value;
                l.number = l.number.map(|n| -n);
            }
            domains.push((letters, g.conditions));
            found.push(l);
        }
        if let Some(l) = found.iter().find(|l| l.value.infinite()) {
            return Ok(Some(endless(vars, l.notes.join(" "))));
        }
        // Once a factor reaches zero, any feasible point works for the other factors.
        let zero = times.is_some()
            && found
                .iter()
                .any(|l| l.reached && !l.rounded && l.value.is_zero());
        let mut pairs = vec![];
        for ((letters, conditions), l) in domains.into_iter().zip(&mut found) {
            if zero && !l.reached {
                let Some(point) = one_case(&int(0), &conditions, &letters, share)? else {
                    return Ok(None);
                };
                if !point.reached {
                    return self.lowest_whole(vars);
                }
                l.at = point.at;
                l.notes = point.notes;
                l.rounded = point.rounded;
                l.reached = true;
            }
            pairs.extend(letters.into_iter().zip(l.at.clone()));
        }
        let reached = found.iter().all(|l| l.reached);
        // The whole only fits for sure where every part does
        let fits = Known::Proven(FITS).text();
        let all_fit = found.iter().all(|l| l.notes.contains(&fits));
        let mut notes: Vec<String> = vec![];
        for n in found.iter().flat_map(|l| &l.notes) {
            if !notes.contains(n) && (all_fit || *n != fits) {
                notes.push(n.clone());
            }
        }
        let mut at = vec![];
        for v in vars {
            let used = |e: &Expr| pairs.iter().any(|p| p.0 == *e);
            if !used(v) && !self.gone.iter().any(|g| g.0 == *v) {
                pairs.push((v.clone(), int(0)));
            }
        }
        for v in vars {
            let e = self.gone.iter().find(|g| g.0 == *v).map_or(v, |g| &g.1);
            at.push(simplify(&e.swap_all(&pairs), &facts));
        }
        let values = found.iter().map(|l| l.value.clone()).collect();
        let numbers: Option<Vec<Big>> = found.iter().map(|l| l.number.clone()).collect();
        let front = number(times.as_ref().unwrap_or(&int(1)), 120)?;
        let (value, number) = match &times {
            Some(n) => (
                n * mul(values),
                numbers
                    .zip(front.clone())
                    .map(|(all, n)| all.into_iter().fold(n, |a, b| a * b)),
            ),
            None => (
                add(values),
                numbers.and_then(|all| all.into_iter().reduce(|a, b| a + b)),
            ),
        };
        Ok(Some(Least {
            value: simplify(&value, &facts),
            number,
            at,
            rounded: found.iter().any(|l| l.rounded),
            notes,
            below: below_all(times.is_some(), front, &found),
            reached,
        }))
    }

    fn lowest_whole(&mut self, vars: &[Expr]) -> Result<Option<Least>, String> {
        let mut one = self.near_one()?;
        let mut least = self.lowest(vars);
        if least.is_err() && one != RBig::ONE {
            // E^-5000 can be put in other units, but what it is made of is still too small for 64 bits
            let unit = Real::new(200).num(&one);
            for t in &mut self.tries {
                t.1 = &t.1 * &unit;
            }
            self.f = Num(one) * &self.f;
            one = RBig::ONE;
            least = self.lowest(vars).or(least);
        }
        let Some(mut least) = least? else {
            return Ok(None);
        };
        if least.value.infinite() {
            return Ok(Some(least));
        }
        // Back to the units of the question
        let real = Real::new(420);
        least.number = least.number.map(|n| n * real.num(&one));
        least.value = Num(one.clone()) * &least.value;
        if let Below::By(s) = least.below
            && s > 0.0
        {
            // Only an exact proof may say 0
            least.below = Below::By((s * one.to_f64().value()).max(f64::MIN_POSITIVE));
        }
        Ok(Some(least))
    }

    // Leaves only conditions that still say something, each of them once. False when nothing fits
    fn tidy(&mut self, vars: &[Expr]) -> Result<bool, String> {
        loop {
            let mut open = vec![];
            for c in self.conditions.drain(..) {
                if !c.letters().is_empty() {
                    // The domain is already a separate condition. A cancelled
                    // equation must not pull the search back onto its hole.
                    if gap(&c).is_zero() {
                        if c.is("Less") {
                            return Ok(false);
                        }
                    } else {
                        open.push(c);
                    }
                    continue;
                }
                match constant_test(&c) {
                    Some(true) => {}
                    Some(false) => return Ok(false),
                    None => return Err("Whether a condition holds is not settled".into()),
                }
            }
            let Some(once) = pair_up(open) else {
                return Ok(false);
            };
            self.conditions = once;
            if !self.use_equation(vars) {
                self.drop_implied();
                return Ok(true);
            }
        }
    }

    // 2/x > 0 says nothing new next to x > 0
    fn drop_implied(&mut self) {
        let mut i = 0;
        while i < self.conditions.len() {
            let c = self.conditions.remove(i);
            let known = Facts::default().with(&raw("And", self.conditions.clone()));
            let gap = gap(&c);
            let sign = known.sign(&gap);
            let said = c.is("Less") && sign.0 > 0 || c.is("LessEqual") && sign.0 >= 0;
            let whole = || gaps(&gap).is_some_and(|all| all.iter().all(|g| never(g, &known)));
            if !said || !whole() {
                self.conditions.insert(i, c);
                i += 1;
            }
        }
    }

    // x + y == 1 means x is 1 - y everywhere, and x y == 1 with y > 0 means x is 1/y.
    // False when no equation gives a letter
    fn use_equation(&mut self, vars: &[Expr]) -> bool {
        let known = Facts::default().with(&raw("And", self.conditions.clone()));
        for plain in [true, false] {
            for (i, c) in self.conditions.iter().enumerate() {
                if !c.is("Equal") {
                    continue;
                }
                let gap = gap(c);
                for v in vars {
                    let Some(slope) = line(&gap, v) else {
                        continue;
                    };
                    let sign = known.sign(&slope);
                    if sign.0 * sign.1 != 1 || plain && slope.num().is_none() {
                        continue;
                    }
                    let value = expand(&(-gap.swap(v, &int(0)) / &slope));
                    self.conditions.remove(i);
                    self.f = self.f.swap(v, &value);
                    for c in &mut self.conditions {
                        *c = c.swap(v, &value);
                    }
                    for g in &mut self.gone {
                        g.1 = g.1.swap(v, &value);
                    }
                    self.gone.push((v.clone(), value));
                    return true;
                }
            }
        }
        false
    }

    // x + 10^-40/x has its low point near 10^-20. Without limits only a look at every size finds it
    fn dip(&self) -> Option<RBig> {
        let [name] = &self.letters[..] else {
            return None;
        };
        let whole = starting_box(&self.conditions, &self.letters).ok()?[0];
        if whole.width().is_finite() || self.units[0] != RBig::ONE {
            return None;
        }
        let mut real = Real::new(200);
        let mut best: Option<(Big, i64)> = None;
        for sign in [1, -1] {
            for k in -60..=60 {
                let x = Num(name::ten(k)) * int(sign);
                let at = Point::from([(name.clone(), real.value(&x, &Point::new())?)]);
                if self
                    .conditions
                    .iter()
                    .any(|c| real.holds(c, &at) != Some(true))
                {
                    continue;
                }
                let Some(v) = real.value(&self.f, &at) else {
                    continue;
                };
                if best.as_ref().is_none_or(|b| v < b.0) {
                    best = Some((v, k));
                }
            }
        }
        let (_, k) = best?;
        // At the end of the sizes tried it is on its way to 0 or without end
        ((4..58).contains(&k.abs())).then(|| name::ten(k))
    }

    // Moves a point onto the conditions it breaks. Few points of a box lie on a sphere in it
    fn move_in(&self, p: &mut Point, real: &mut Real) -> bool {
        for _ in 0..4 {
            let mut broken = vec![];
            for c in &self.conditions {
                let gap = gap(c);
                let Some(v) = real.value(&gap, p) else {
                    return false;
                };
                if size(&v) > -100 && (c.is("Equal") || is_neg(&v)) {
                    broken.push(gap);
                }
            }
            if broken.is_empty() {
                return true;
            }
            if !settle_on(&broken, p, real) {
                return false;
            }
        }
        false
    }

    // Puts numbers such as 10^-30 in other units, so that 10^-9 is small next to what the formula does.
    // Gives what 1 stands for in its value
    fn near_one(&mut self) -> Result<RBig, String> {
        let limits = |p: &Problem| tight_box(&p.conditions, &p.letters).map_err(|e| e.to_string());
        self.units = vec![RBig::ONE; self.letters.len()];
        for (i, r) in limits(self)?.iter().enumerate() {
            let far = r.lo.abs().max(r.hi.abs());
            if !far.is_finite() || far == 0.0 || (1e-3..1e5).contains(&far) {
                continue;
            }
            let unit = name::ten(far.log10().round() as i64);
            let x = Sym(self.letters[i].clone());
            let wide = Num(unit.clone()) * &x;
            self.f = self.f.swap(&x, &wide);
            for c in &mut self.conditions {
                *c = c.swap(&x, &wide);
            }
            self.units[i] = unit;
        }
        if let Some(unit) = self.dip() {
            let x = Sym(self.letters[0].clone());
            let wide = Num(unit.clone()) * &x;
            self.f = self.f.swap(&x, &wide);
            for c in &mut self.conditions {
                *c = c.swap(&x, &wide);
            }
            self.units[0] = unit;
        }
        let boxes = limits(self)?;
        let mut dice = Dice(0x9E37_79B9_7F4A_7C15);
        let mut real = Real::new(200);
        let mut points: Vec<Point> = vec![];
        for _ in 0..90 {
            let named = self.letters.iter().cloned();
            let at = boxes.iter().map(|r| real.float(place(r, dice.next())));
            points.push(named.zip(at).collect());
        }
        for c in &mut self.conditions {
            let gap = &c.args()[1] - &c.args()[0];
            let mut sizes: Vec<isize> = points
                .iter()
                .filter_map(|p| real.value(&gap, p))
                .filter(|v| !is_zero(v))
                .map(|v| size(&v))
                .collect();
            sizes.sort();
            if let Some(unit) = far_from_one(&sizes) {
                let sides = c.args().iter().map(|a| a / Num(unit.clone())).collect();
                *c = raw(c.head(), sides);
            }
        }
        let mut good: Vec<(Vec<f64>, Big)> = vec![];
        let mut all: Vec<Big> = vec![];
        let until = Instant::now() + Duration::from_millis(300);
        for mut p in points {
            all.extend(real.value(&self.f, &p));
            if Instant::now() < until && self.move_in(&mut p, &mut real) {
                let at = p.values().map(plain).collect();
                good.extend(real.value(&self.f, &p).map(|v| (at, v)));
            }
        }
        good.sort_by(|a, b| a.1.partial_cmp(&b.1).unwrap());
        // What the formula does away from the points that fit says nothing about its size there
        if good.len() > 2 {
            all = good.iter().map(|g| g.1.clone()).collect();
        }
        all.sort_by(|a, b| a.partial_cmp(b).unwrap());
        // How far the values lie above the lowest one
        let rise: Vec<isize> = all
            .iter()
            .map(|v| v - &all[0])
            .filter(|v| !is_zero(v))
            .map(|v| size(&v))
            .collect();
        // Small everywhere, or large even close to the lowest
        let unit = match far_from_one(&rise) {
            Some(unit) if unit < RBig::ONE => Some(unit),
            _ => far_from_one(&rise[..rise.len().min(5)]).filter(|u| *u > RBig::ONE),
        };
        self.tries = good;
        let Some(unit) = unit else {
            return Ok(RBig::ONE);
        };
        self.f = &self.f / Num(unit.clone());
        for t in &mut self.tries {
            t.1 = &t.1 / real.num(&unit);
        }
        Ok(unit)
    }

    fn look(&self, extra: &[Expr], conditions: &[Expr], seconds: f64) -> Result<Found, String> {
        let mut all = conditions.to_vec();
        all.extend(extra.iter().cloned());
        let claims = claims(&all, &self.letters).map_err(|e| e.to_string())?;
        let search = Search {
            claims: &claims,
            letters: &self.letters,
            boxes: tight_box(&all, &self.letters).map_err(|e| e.to_string())?,
            time: Duration::from_secs_f64(seconds),
        };
        Ok(search.run())
    }

    fn lowest(&self, vars: &[Expr]) -> Result<Option<Least>, String> {
        if self.letters.is_empty() {
            let one = vars.iter().all(|v| self.gone.iter().any(|g| g.0 == *v));
            return Ok(Some(Least {
                value: simplify(&self.f, &Facts::default()),
                number: number(&self.f, 60)?,
                at: self.places(vars, &[], &[]).ok_or(NO_PLACE)?,
                rounded: false,
                notes: if one {
                    vec![Known::Proven(FITS).text()]
                } else {
                    vec![]
                },
                below: if one { Below::By(0.0) } else { Below::Same },
                reached: true,
            }));
        }
        if let Some(least) = self.turning(vars) {
            return least.map(Some);
        }
        if let Some(note) = self.falls() {
            return Ok(Some(endless(vars, note)));
        }
        // A curve such as x^2 + y^2 == 1 is given a little width while looking, never while proving
        let mut soft = vec![];
        for c in &self.conditions {
            if c.is("Equal") {
                let gap = &c.args()[0] - &c.args()[1];
                let wide = Num(RBig::try_from(SOFT).unwrap());
                soft.push(raw("LessEqual", vec![gap.clone(), wide.clone()]));
                soft.push(raw("LessEqual", vec![-wide, gap]));
            } else {
                soft.push(c.clone());
            }
        }
        let under = |n: f64| {
            raw(
                "LessEqual",
                vec![self.f.clone(), Num(RBig::try_from(n).unwrap())],
            )
        };
        // Any value at all will do for the first point
        let flat = self.f.letters().is_empty();
        let any = raw(
            "LessEqual",
            vec![int(0), raw("Power", vec![self.f.clone(), int(2)])],
        );
        let any = if flat { vec![] } else { vec![any] };
        let mut at = match self.look(&any, &soft, self.seconds * 0.3)? {
            Found::Nowhere => return Ok(None),
            Found::At(at) => at,
            Found::Stuck(_) => match self.tries.first() {
                Some(t) => t.0.clone(),
                None => return Err("No point that fits the conditions was found".into()),
            },
        };
        let mut value = self
            .value(&at)
            .ok_or("The formula has no value at a point that fits")?;
        if flat && let Some(exact) = self.polish(&at, value, 0.05) {
            return self.write(&exact, vars, Below::Same).map(Some);
        }
        // From anywhere, one step leads to the bottom of a bowl such as x^2 + y^2 - x y
        let smooth = |l: &Name| poly_in(&self.f, &Sym(l.clone())).is_some_and(|c| c.len() < 4);
        if self.letters.iter().all(smooth)
            && let Some(exact) = self.polish(&at, value, f64::INFINITY)
            && self.lowest_by_rules(&exact)
        {
            return self.write(&exact, vars, Below::By(0.0)).map(Some);
        }
        let first = 1.0 + value.abs();
        // Keep asking for something lower. The steps grow while it works and shrink when it does not.
        // Once they are this small, look for the exact point and spend these seconds on proving it lowest
        let tests = [(1e-2, 0.05), (1e-5, 0.05), (1e-7, 0.6)];
        let until = Instant::now() + Duration::from_secs_f64(self.seconds * 1.5);
        let (mut test, mut walks) = (0, 40);
        let mut best = None;
        let mut tries = self.tries.iter();
        let mut step = 1.0f64.max(value.abs());
        let mut row = 0;
        for _ in 0..400 {
            let Some((small, share)) = tests.get(test) else {
                break;
            };
            if Instant::now() > until {
                break;
            }
            if step <= small * 1.0f64.max(value.abs()) {
                let exact = self.polish(&at, value, 0.05);
                if let Some(exact) = &exact
                    && self.lowest_by_rules(exact)
                {
                    return self.write(exact, vars, Below::By(0.0)).map(Some);
                }
                // A slope can be too small to count next to the rest and still lead down
                let from: Vec<Expr> = match &exact {
                    Some(exact) => exact
                        .x
                        .iter()
                        .map(|x| self.place(x, exact.digits))
                        .collect(),
                    None => at
                        .iter()
                        .map(|x| Num(RBig::try_from(*x).unwrap()))
                        .collect(),
                };
                let walked = walk_down(&self.f, &self.conditions, &self.letters, &from, until);
                let to = walked.as_ref().and_then(|w| w.to.as_ref());
                if walks > 0
                    && let Some(next) = to.and_then(|to| self.rough(to))
                {
                    walks -= 1;
                    (at, value) = next;
                    best = None;
                    continue;
                }
                let Some(mut exact) = exact else {
                    test += 1;
                    continue;
                };
                exact.doubt = walked.and_then(|w| w.doubt);
                match self.below(&exact, share * self.seconds)? {
                    (Found::Nowhere, sliver) => {
                        // Next to a large value the sliver is wide enough to hide a lower place
                        let hidden = tries.next().filter(|t| {
                            let gap = &t.1 - &exact.value;
                            is_neg(&gap) && size(&gap) > size(&exact.value) - 150
                        });
                        let Some(t) = hidden else {
                            return self.write(&exact, vars, Below::By(sliver)).map(Some);
                        };
                        (at, value) = (t.0.clone(), plain(&t.1));
                        best = None;
                    }
                    (Found::At(next), _) => {
                        value = self.value(&next).unwrap();
                        at = next;
                        best = None;
                    }
                    (Found::Stuck(_), _) => {
                        best = Some(exact);
                        test += 1;
                    }
                }
                continue;
            }
            match self.look(&[under(value - step)], &soft, self.seconds * 0.04)? {
                Found::At(next) => {
                    let now = self.value(&next).unwrap();
                    row += 1;
                    step = (step * 1.7f64.max(row as f64)).max(value - now);
                    (value, at) = (now, next);
                }
                _ => {
                    row = 0;
                    step = if step > 1e6 * 1.0f64.max(value.abs()) {
                        step.sqrt()
                    } else {
                        step / 4.0
                    };
                }
            }
            if value < -1e200 {
                let note = "It keeps getting lower, past 10^200 in size, and nothing stopped it. That is strong evidence, not a proof.";
                return Ok(Some(endless(vars, note.into())));
            }
        }
        if let Some(exact) = best {
            return self.write(&exact, vars, Below::Unsure).map(Some);
        }
        let far = value < -1e12 * first
            || at
                .iter()
                .any(|x| x.abs() > 1e100 || *x != 0.0 && x.abs() < 1e-100);
        Err(format!(
            "No exact point was found. The best one so far is {}{}",
            self.show(&at),
            if far {
                ", and it was still getting better there. There may be no best value. Check that place with Limit"
            } else {
                ""
            }
        ))
    }

    // The short name of a number, or all of its digits
    fn place(&self, x: &Big, digits: usize) -> Expr {
        let whole = || Num(RBig::try_from(x.clone()).unwrap());
        self.named(x, digits).unwrap_or_else(whole)
    }

    fn named(&self, x: &Big, digits: usize) -> Option<Expr> {
        if size(x) < if digits < 56 { -105 } else { -300 } {
            return Some(int(0));
        }
        name::closed_form(x, &name::hints(&[&self.f], &int(-999)), digits)
    }

    // Is what lies above this point known to be 0 or more, or a sum of squares? Then nothing that fits is lower
    fn lowest_by_rules(&self, exact: &Exact) -> bool {
        let mut pairs = vec![];
        for (l, x) in self.letters.iter().zip(&exact.x) {
            if poly_in(&self.f, &Sym(l.clone())).is_none() {
                return false;
            }
            let Some(x) = self.named(x, exact.digits) else {
                return false;
            };
            pairs.push((Sym(l.clone()), x));
        }
        let mut above = &self.f - self.f.swap_all(&pairs);
        let known = Facts::default().with(&raw("And", self.conditions.clone()));
        if known.sign(&simplify(&above, &known)).0 >= 0 {
            return true;
        }
        let real = Real::new(420);
        // A condition that holds it back adds to the value everywhere it is met
        for (g, pull) in exact.active.iter().zip(&exact.pulls) {
            // 10^-4 x^2 <= 10^-4 pulls 10^4 times harder than x^2 <= 1, and that number has no short name
            let unit = expand(g).terms()[0].split_number().0;
            let Some(pull) = self.named(&(pull * real.num(&unit)), exact.digits) else {
                return false;
            };
            above = above - pull * g / Num(unit);
        }
        all_squares(&above, &self.letters)
    }

    // A point in plain numbers with its value
    fn rough(&self, to: &[Expr]) -> Option<(Vec<f64>, f64)> {
        let number = |e| settled(e, &Point::new(), 20).map(|v| plain(&v));
        let to: Vec<f64> = to.iter().map(number).collect::<Option<_>>()?;
        let value = self.value(&to)?;
        Some((to, value))
    }

    // Is anything that fits lower than this point, beyond a sliver?
    fn below(&self, exact: &Exact, seconds: f64) -> Result<(Found, f64), String> {
        // Mixing in the conditions that hold it back keeps the search away from a crawl along their edge
        let mut mixed = self.f.clone();
        for (g, pull) in exact.active.iter().zip(&exact.pulls) {
            if let Ok(pull) = RBig::try_from(plain(pull)) {
                mixed = mixed - Num(pull) * g;
            }
        }
        let mixed = expand(&mixed);
        let v = plain(&exact.value);
        let mut out = (Found::Stuck(vec![]), 0.0);
        // A lowest value of 10^-20 is only pinned down by a sliver far below it. That works or fails at once
        let small = v.abs() < 1e-3 && v.abs() > 1e-290 && size(&exact.value) > -170;
        let mut slivers = vec![];
        if small {
            slivers.push((1e-9 * v.abs(), seconds.min(0.2)));
        }
        for part in [1e-9, 1e-6] {
            // Nothing lower by more than 10 would say nothing about a value of 1/5
            if !small || part < 1e-3 * v.abs() {
                slivers.push((part * 1.0f64.max(v.abs()), seconds));
            }
        }
        if slivers.len() == 1 {
            slivers.push((1e-4 * v.abs(), seconds));
        }
        for (sliver, seconds) in slivers {
            let target = Num(RBig::try_from(v - sliver).unwrap());
            let mut extra = vec![raw("LessEqual", vec![self.f.clone(), target.clone()])];
            if !exact.active.is_empty() {
                extra.push(raw("LessEqual", vec![mixed.clone(), target]));
            }
            out = (self.look(&extra, &self.conditions, seconds)?, sliver);
            if !matches!(out.0, Found::Stuck(_)) {
                break;
            }
        }
        Ok(out)
    }

    // Names the numbers and says how sure they are
    fn write(&self, exact: &Exact, vars: &[Expr], below: Below) -> Result<Least, String> {
        let hints = name::hints(&[&self.f], &int(-999));
        let digits = exact.digits;
        let named: Vec<Option<Expr>> = exact.x.iter().map(|x| self.named(x, digits)).collect();
        // What is left of a value of 0 after rounding
        let gone = size(&exact.value) < -170;
        let mut value = if gone {
            Some(int(0))
        } else {
            name::closed_form(&exact.value, &hints, 56)
        };
        let mut rounded = value.is_none() || named.iter().any(|n| n.is_none());
        let mut how = Known::Digits(digits).text();
        let mut reached = true;
        if named.iter().all(|n| n.is_some()) {
            let pairs: Vec<(Expr, Expr)> = self
                .letters
                .iter()
                .map(|l| Sym(l.clone()))
                .zip(named.iter().map(|n| n.clone().unwrap()))
                .collect();
            let e = simplify(&self.f.swap_all(&pairs), &Facts::default());
            // Each point is allowed exactly when its conditions hold exactly
            let mut left_out = false;
            let fits = self.conditions.iter().all(|c| {
                let c = c.swap_all(&pairs);
                let gap = simplify(&(&c.args()[1] - &c.args()[0]), &Facts::default());
                let sign = Facts::default().sign(&gap);
                left_out |= c.is("Less") && sign == (0, 0);
                match c.head() {
                    "Equal" => sign == (0, 0),
                    _ => sign.0 >= 0,
                }
            });
            if number(&e, 40).is_ok_and(|n| n.is_none()) {
                return Err(NO_ORDER.into());
            }
            if settled(&e, &Point::new(), 40).is_none() {
                // y^2/x^2 can come to anything next to 0, so a point that fits has to get this low
                let v = plain(&exact.value);
                let near = Num(RBig::try_from(v + 1e-6 * v.abs().max(1.0)).unwrap());
                let low = raw("LessEqual", vec![self.f.clone(), near]);
                let found = self.look(&[low], &self.conditions, self.seconds * 0.3)?;
                if !matches!(found, Found::At(_)) {
                    let place: Vec<f64> = exact.x.iter().map(plain).collect();
                    return Err(format!(
                        "The best value lies next to {}, where the formula has no value. Look there with Limit, or keep that spot out of the range",
                        self.show(&place)
                    ));
                }
                reached = false;
                how = format!(
                    "{how} The formula has no value at the point itself, so it only gets close to this."
                );
            } else if fits && !e.has_head(&["Root"]) {
                how = Known::Proven(if left_out { NEVER_THERE } else { FITS }).text();
                reached = !left_out;
                rounded = false;
                // The short name of the number stands in only where it is the same number
                let short = value.take().filter(|b| weight(b) < weight(&e));
                let same = short
                    .as_ref()
                    .map(|b| is_zero_expr(&(&e - b), &Facts::default()));
                value = match same {
                    Some(Verdict::Proven) => short,
                    Some(Verdict::Likely(n)) => {
                        how += &format!(" Its value matches this short form to {n} digits.");
                        short
                    }
                    _ => Some(e),
                };
            }
        }
        if rounded {
            how = "No short exact form was found, so some numbers here are rounded.".into();
        }
        let mut notes = vec![how];
        notes.extend(exact.doubt.map(String::from));
        let value = match value {
            Some(e) => e,
            None => plain_number(&exact.value, 20).ok_or("The lowest value has no plain number")?,
        };
        Ok(Least {
            at: self.places(vars, &named, &exact.x).ok_or(NO_PLACE)?,
            // 1 - Tanh[154] is far below the digits of the point, and still above 1 - Tanh[329]
            number: match (rounded, gone) {
                (false, _) => number(&value, 120)?,
                (_, true) => Some(Real::new(420).int(0)),
                _ => Some(exact.value.clone()),
            },
            value,
            rounded,
            notes,
            below,
            reached,
        })
    }

    // The range of the only letter, when plain limits are all there is
    fn span(&self) -> Option<(&Name, [End; 2])> {
        let [name] = &self.letters[..] else {
            return None;
        };
        let mut above = vec![];
        for c in &self.conditions {
            if c.is("Equal") {
                return None;
            }
            above.push((&c.args()[1] - &c.args()[0], c.is("Less")));
        }
        let ends = ends(&above, &Sym(name.clone()))?;
        if let [Some((lo, _)), Some((hi, _))] = &ends
            && sign_of(&(hi - lo)) != Some(1)
        {
            return None;
        }
        Some((name, ends))
    }

    // With one letter, the lowest place is an end or a place where the slope goes from down to up
    fn turning(&self, vars: &[Expr]) -> Option<Result<Least, String>> {
        let (name, ends) = self.span()?;
        let x = Sym(name.clone());
        let until = Instant::now() + Duration::from_secs_f64(self.seconds * 0.4);
        let turns = Turns::new(name, [0, 1].map(|i| ends[i].as_ref().map(|e| &e.0)), until);
        if !turns.covers(&self.f) {
            return None;
        }
        let slope = turns.signs(&diff(&self.f, &x), 9)?;
        let mut best: Option<Least> = None;
        for (i, falls) in [(0, slope.signs[0] > 0), (1, *slope.signs.last()? < 0)] {
            if !falls {
                continue;
            }
            match self.at_end(name, &ends, i, vars)? {
                Ok(l) if !l.value.infinite() => best = Some(pick(best, l)?),
                other => return Some(other),
            }
        }
        // Naming a number takes a while, so only the lowest are worked out in full
        let mut low = vec![];
        for (i, c) in slope.cuts.iter().enumerate() {
            if slope.signs[i] < 0 && slope.signs[i + 1] > 0 {
                let point = Point::from([(name.clone(), c.at.clone())]);
                low.push((settled(&self.f, &point, 60)?, c));
            }
        }
        low.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
        for (value, c) in low {
            let known = best.as_ref().and_then(|b| b.number.as_ref());
            if known.is_some_and(|n| *n < value && !close(n, &value)) {
                break;
            }
            match self.at_turn(value, c, &turns, vars) {
                Ok(l) => best = Some(pick(best, l)?),
                Err(why) => return Some(Err(why)),
            }
        }
        best.map(Ok)
    }

    // The value at one end, or what the formula heads for there
    fn at_end(
        &self,
        name: &Name,
        ends: &[End; 2],
        i: usize,
        vars: &[Expr],
    ) -> Option<Result<Least, String>> {
        let x = Sym(name.clone());
        let least = |value: Expr, at: Expr, note: &'static str, reached: bool| {
            Some(Ok(Least {
                number: number(&value, 120).ok()?,
                value,
                at: self.places(vars, &[Some(at)], &[])?,
                rounded: false,
                notes: vec![Known::Proven(note).text()],
                below: Below::By(0.0),
                reached,
            }))
        };
        let facts = Facts::default();
        let to = match &ends[i] {
            Some((at, open)) => {
                let mut real = Real::new(400);
                let place = |g: &Expr| real.holds(&g.swap(&x, at), &Point::new());
                if gaps(&self.f)?.iter().map(place).all(|g| g == Some(false)) {
                    let value = simplify(&self.f.swap(&x, at), &facts);
                    let note = if *open { NEVER_THERE } else { FITS };
                    return least(value, at.clone(), note, !open);
                }
                at.clone()
            }
            None if i == 0 => -sym("Infinity"),
            None => sym("Infinity"),
        };
        let v = limit(&self.f, &x, &to, i == 0, &facts)?;
        if near_limit(&self.f, &x, &to, i == 0, &v, &facts) != Some(true) {
            return None;
        }
        if v.infinite() {
            let to = Num(self.units[0].clone()) * to;
            let note = format!("Proven: it gets lower without end as {name} goes to {to}.");
            return v.leading_minus().then(|| Ok(endless(vars, note)));
        }
        let note = "it gets as close to this as you like on the way there, but never quite";
        least(v, to, note, false)
    }

    // The value where the slope goes from down to up
    fn at_turn(&self, value: Big, c: &Cut, turns: &Turns, vars: &[Expr]) -> Result<Least, String> {
        let size = plain(&value).abs();
        let exact = Exact {
            x: vec![c.at.clone()],
            value,
            active: vec![],
            pulls: vec![],
            digits: 56,
            doubt: None,
        };
        let mut least = self.write(&exact, vars, Below::By(0.0))?;
        // The digits that are not shown, or not proven, leave room for this much
        if least.rounded {
            least.below = Below::By(1e-19 * size);
        } else {
            let hints = name::hints(&[&self.f], &int(-999));
            let named = name::closed_form(&c.at, &hints, 56);
            if !named.is_some_and(|e| turns.is_zero_at(&c.zero, &e)) {
                least.below = Below::By(1e-50 * size);
            }
        }
        Ok(least)
    }

    // With one letter, the limit at either end can prove that it falls without end
    fn falls(&self) -> Option<String> {
        let (name, ends) = self.span()?;
        let x = Sym(name.clone());
        let [lo, hi] = ends.map(|end| end.map(|e| e.0));
        let facts = Facts::default();
        for (to, up) in [
            (lo.unwrap_or(-sym("Infinity")), true),
            (hi.unwrap_or(sym("Infinity")), false),
        ] {
            let Some(v) = limit(&self.f, &x, &to, up, &facts) else {
                continue;
            };
            if v.infinite()
                && v.leading_minus()
                && near_limit(&self.f, &x, &to, up, &v, &facts) == Some(true)
            {
                return Some(format!(
                    "Proven: it gets lower without end as {name} goes to {}.",
                    Num(self.units[0].clone()) * to
                ));
            }
        }
        None
    }

    // Where each letter of the question ends up. Those without a short name are worked out from all their digits in x
    fn places(&self, vars: &[Expr], named: &[Option<Expr>], x: &[Big]) -> Option<Vec<Expr>> {
        let real = Real::new(420);
        let mut pairs = vec![];
        let mut at = Point::new();
        for (i, l) in self.letters.iter().enumerate() {
            let unit = &self.units[i];
            if let Some(e) = &named[i] {
                let e = simplify(&(Num(unit.clone()) * e), &Facts::default());
                pairs.push((Sym(l.clone()), e));
            } else {
                at.insert(l.clone(), &x[i] * real.num(unit));
            }
        }
        for v in vars {
            // Any value does
            if !self.letters.iter().any(|l| Sym(l.clone()) == *v)
                && !self.gone.iter().any(|g| g.0 == *v)
            {
                pairs.push((v.clone(), int(0)));
            }
        }
        let mut out = vec![];
        for v in vars {
            let e = self.gone.iter().find(|g| g.0 == *v).map_or(v, |g| &g.1);
            let e = simplify(&e.swap_all(&pairs), &Facts::default());
            out.push(if e.letters().is_empty() {
                e
            } else {
                plain_number(&settled(&e, &at, 60)?, 20)?
            });
        }
        Some(out)
    }

    fn show(&self, at: &[f64]) -> String {
        let parts: Vec<String> = self
            .letters
            .iter()
            .zip(at)
            .zip(&self.units)
            .map(|((l, x), unit)| {
                let x = super::simplify::short(x * unit.to_f64().value());
                format!("{l} = {x}")
            })
            .collect();
        parts.join(", ")
    }

    fn value(&self, at: &[f64]) -> Option<f64> {
        let named: Vec<(Name, f64)> = self
            .letters
            .iter()
            .cloned()
            .zip(at.iter().copied())
            .collect();
        super::search::value_at(&self.f, &named)
    }

    // At the lowest point the slope is a mix of the slopes of the conditions it rests on.
    // Newton steps from a rough point give it to many digits. Only conditions within reach of that point count
    fn polish(&self, at: &[f64], value: f64, reach: f64) -> Option<Exact> {
        let mut real = Real::new(420);
        let start: Point = self
            .letters
            .iter()
            .cloned()
            .zip(at.iter().map(|x| real.float(*x)))
            .collect();
        let claims: Vec<Claim> = self
            .conditions
            .iter()
            .map(|c| Claim::new(c, &self.letters).ok())
            .collect::<Option<_>>()?;
        // Near means near for numbers of this size
        let wide = at.iter().fold(1.0f64, |w, x| w.max(x.abs()));
        let mut always = vec![];
        let mut maybe = vec![];
        for c in &claims {
            if c.need == Need::Zero {
                always.push(c.e.clone());
                continue;
            }
            let v = plain(&real.value(&c.e, &start)?).abs();
            if v < reach * wide {
                maybe.push((v, c.e.clone()));
            }
        }
        maybe.sort_by(|a, b| a.0.total_cmp(&b.0));
        maybe.truncate(6);
        let mut picks: Vec<u32> = (0..1u32 << maybe.len()).collect();
        // Start with the conditions the rough point nearly touches
        let near = maybe.iter().filter(|m| m.0 < 1e-3 * wide).count();
        let likely = (1u32 << near) - 1;
        picks.sort_by_key(|p| ((p ^ likely).count_ones(), *p));
        for pick in picks {
            let mut active = always.clone();
            for (i, m) in maybe.iter().enumerate() {
                if pick >> i & 1 == 1 {
                    active.push(m.1.clone());
                }
            }
            if active.len() > self.letters.len() + always.len() {
                continue;
            }
            let found = self.newton(&start, &active, &mut real);
            let found = found.or_else(|| self.pinned(&start, at, &active, &mut real));
            let Some((x, mut pulls, digits)) =
                found.or_else(|| self.corner(&start, &active, &mut real))
            else {
                continue;
            };
            let point: Point = self
                .letters
                .iter()
                .cloned()
                .zip(x.iter().cloned())
                .collect();
            // How closely the point is known decides what may count as rounding
            let near = if digits < 56 { 200 } else { 330 };
            let good = claims.iter().all(|c| {
                real.value(&c.e, &point).is_some_and(|v| match c.need {
                    _ if size(&v) < parts(&c.e, &point, &mut real).max(0) - near => true,
                    Need::Zero => false,
                    _ => !is_neg(&v),
                })
            });
            let mut held = true;
            for p in &mut pulls[always.len()..] {
                if is_neg(p) {
                    held &= size(p) < -100;
                    *p = real.int(0);
                }
            }
            if !good || !held {
                continue;
            }
            // Off the curve the rough point can be a little lower than anything on it
            let pull: f64 = pulls[..always.len()].iter().map(|p| plain(p).abs()).sum();
            if let Some(v) = settled(&self.f, &point, 60)
                && plain(&v) <= value + 1e-5 * 1.0f64.max(value.abs()) + 2.0 * SOFT * pull
            {
                return Some(Exact {
                    x,
                    value: v,
                    active,
                    pulls,
                    digits,
                    doubt: None,
                });
            }
        }
        None
    }

    // As many conditions as letters meet in one point, even where the formula has no slope, as Sqrt[x] at 0
    fn corner(
        &self,
        start: &Point,
        active: &[Expr],
        real: &mut Real,
    ) -> Option<(Vec<Big>, Vec<Big>, usize)> {
        let mut at = start.clone();
        if active.len() != self.letters.len() || !settle_on(active, &mut at, real) {
            return None;
        }
        // Two that run along the same line there leave more than one point
        let mut table = vec![];
        for g in active {
            let mut row = vec![];
            for l in &self.letters {
                row.push(real.value(&diff(g, &Sym(l.clone())), &at)?);
            }
            row.push(real.int(0));
            table.push(row);
        }
        solve_numbers(table)?;
        Some((
            at.into_values().collect(),
            vec![real.int(0); active.len()],
            56,
        ))
    }

    // Every point of a line such as x + y == 1 can be lowest. Hold one letter at a simple number and it is one point
    fn pinned(
        &self,
        start: &Point,
        at: &[f64],
        active: &[Expr],
        real: &mut Real,
    ) -> Option<(Vec<Big>, Vec<Big>, usize)> {
        for wide in [0.3, 0.03, 0.003] {
            for (l, x) in self.letters.iter().zip(at) {
                let (lo, hi) = (
                    RBig::try_from(x - wide).ok()?,
                    RBig::try_from(x + wide).ok()?,
                );
                let mut held = active.to_vec();
                held.push(Sym(l.clone()) - Num(RBig::simplest_in(lo, hi)));
                let Some((x, mut pulls, digits)) = self.newton(start, &held, real) else {
                    continue;
                };
                // The point is only lowest if nothing had to be held back
                if pulls.pop().is_some_and(|p| size(&p) < -100) {
                    return Some((x, pulls, digits));
                }
            }
        }
        None
    }

    fn newton(
        &self,
        start: &Point,
        active: &[Expr],
        real: &mut Real,
    ) -> Option<(Vec<Big>, Vec<Big>, usize)> {
        let x: Vec<Expr> = self.letters.iter().map(|l| Sym(l.clone())).collect();
        let (n, m) = (x.len(), active.len());
        let pulls: Vec<Name> = (0..m)
            .map(|j| format!("pull{j}$").as_str().into())
            .collect();
        let mut mix = self.f.clone();
        for (g, p) in active.iter().zip(&pulls) {
            mix = mix - Sym(p.clone()) * g;
        }
        let mut rows: Vec<Expr> = x.iter().map(|v| diff(&mix, v)).collect();
        rows.extend(active.iter().cloned());
        let mut all = x.clone();
        all.extend(pulls.iter().map(|p| Sym(p.clone())));
        let slopes: Vec<Vec<Expr>> = rows
            .iter()
            .map(|r| all.iter().map(|v| diff(r, v)).collect())
            .collect();
        let mut at = start.clone();
        for p in &pulls {
            at.insert(p.clone(), real.int(0));
        }
        if m > 0 {
            // First guess for the pulls: the mix that comes closest to the slope
            let mut grad = vec![];
            for v in &x {
                grad.push(real.value(&diff(&self.f, v), &at)?);
            }
            let mut j = vec![];
            for g in active {
                let mut row = vec![];
                for v in &x {
                    row.push(real.value(&diff(g, v), &at)?);
                }
                j.push(row);
            }
            let mut table = vec![];
            for a in 0..m {
                let mut row = vec![];
                for b in 0..=m {
                    let mut sum = real.int(0);
                    for k in 0..n {
                        sum += &j[a][k] * if b == m { &grad[k] } else { &j[b][k] };
                    }
                    row.push(sum);
                }
                table.push(row);
            }
            for (p, v) in pulls.iter().zip(solve_numbers(table)?) {
                at.insert(p.clone(), v);
            }
        }
        // Where Tanh[x] is flat its slope is tiny, yet it is not 0
        let mut whole = vec![];
        for r in &rows {
            let all = parts(r, &at, real);
            // One that starts at 0 says nothing about its size
            whole.push(if all < -(1 << 50) { 0 } else { all.min(0) });
        }
        // The last step for each letter, with its share of the step before that
        let mut last: Vec<(Big, f64)> = vec![];
        let mut jump = -9;
        for round in 0..90 {
            let mut table = vec![];
            let mut worst = isize::MIN;
            for ((r, s), whole) in rows.iter().zip(&slopes).zip(&whole) {
                let v = real.value(r, &at)?;
                if !is_zero(&v) {
                    worst = worst.max(size(&v) - whole);
                }
                let mut row = vec![];
                for e in s {
                    row.push(real.value(e, &at)?);
                }
                row.push(v);
                table.push(row);
            }
            if worst < -360 {
                let get = |k: &Name| at[k].clone();
                return Some((
                    self.letters.iter().map(get).collect(),
                    pulls.iter().map(get).collect(),
                    // A flat bottom says less about where it is
                    if round - jump < 5 { 30 } else { 56 },
                ));
            }
            // A letter that has already settled at a flat bottom has nothing left to say
            for (i, row) in table.iter_mut().enumerate() {
                if row.iter().all(|v| size(v) < -300) {
                    row[i] = real.int(1);
                }
            }
            let mut step = solve_numbers(table)?;
            // At a flat bottom, as in x^4, each step is the same share of the last. Go where they lead at once
            let mut next = vec![];
            for (i, s) in step.iter_mut().enumerate() {
                let mut share = 0.0;
                if let Some((before, old)) = last.get(i)
                    && !is_zero(before)
                {
                    let part = &*s / before;
                    share = plain(&part);
                    if share > 0.2 && share < 0.95 && (share - old).abs() < 0.02 {
                        *s = &*s / (real.int(1) - part);
                        jump = round;
                    }
                }
                next.push((s.clone(), share));
            }
            last = if jump == round { vec![] } else { next };
            for (v, s) in all.iter().zip(step) {
                if let Sym(k) = v {
                    *at.get_mut(k).unwrap() -= s;
                }
            }
        }
        None
    }
}
