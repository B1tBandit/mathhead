use super::{
    calculus::{diff, limit},
    eval::near_limit,
    expr::{Expr, Name, Sym, expand, int, negative, raw, sym},
    gaps::{gaps, never},
    name,
    range::{Tape, range},
    real::{Big, Point, Real, is_neg, is_zero, plain, settled},
    reduce::{exact_sign, isolate},
    simplify::{Desk, Facts, Verdict, is_zero_expr, settle_on, weight},
};
use std::time::Instant;

// A place where a formula is 0
pub struct Cut {
    pub at: Big,
    // It lies between these two, and nothing else that matters does
    near: [f64; 2],
    // The part of the formula that is 0 here
    pub zero: Expr,
}

// The sign of a formula from one end of a range to the other
pub struct Signs {
    // One before each cut and one after the last
    pub signs: Vec<i32>,
    pub cuts: Vec<Cut>,
    // It may also touch 0 at single places that are not listed
    pub rests: bool,
}

// Finds where a formula of one letter changes sign, from where its slope does.
// What only rises or only falls goes through 0 once at most, so every step down leaves less to look for
pub struct Turns<'a> {
    x: &'a Name,
    letter: Expr,
    ends: [Option<&'a Expr>; 2],
    facts: Facts,
    until: Instant,
}

fn same_sign(s: i32, rests: bool) -> Option<Signs> {
    Some(Signs {
        signs: vec![s],
        cuts: vec![],
        rests,
    })
}

// Formulas without a jump or a corner
pub fn smooth(f: &Expr) -> bool {
    !f.has_head(&[
        "Abs",
        "Max",
        "Min",
        "Sign",
        "Floor",
        "Ceiling",
        "Round",
        "Mod",
        "Piecewise",
        "UnitStep",
        "HeavisideTheta",
    ])
}

impl<'a> Turns<'a> {
    pub fn new(x: &'a Name, ends: [Option<&'a Expr>; 2], until: Instant) -> Turns<'a> {
        let letter = Sym(x.clone());
        let mut facts = Facts::default();
        if let Some(a) = ends[0] {
            facts.learn(&raw("Less", vec![a.clone(), letter.clone()]));
        }
        if let Some(b) = ends[1] {
            facts.learn(&raw("Less", vec![letter.clone(), b.clone()]));
        }
        Turns {
            x,
            letter,
            ends,
            facts,
            until,
        }
    }

    // Does f have a value everywhere between the ends, without a jump or a corner?
    pub fn covers(&self, f: &Expr) -> bool {
        smooth(f) && gaps(f).is_some_and(|all| all.iter().all(|g| self.clear(g, 4)))
    }

    // Is this true nowhere between the ends?
    fn clear(&self, g: &Expr, depth: usize) -> bool {
        if never(g, &self.facts) {
            return true;
        }
        match g.head() {
            "And" => g.args().iter().any(|a| self.clear(a, depth)),
            "Or" => g.args().iter().all(|a| self.clear(a, depth)),
            head @ ("Equal" | "Less" | "LessEqual") if depth > 0 => {
                let Some(s) = self.signs(&(&g.args()[1] - &g.args()[0]), depth - 1) else {
                    return false;
                };
                let off = s.cuts.is_empty() && !s.rests;
                let below = s.signs.iter().all(|s| *s < 0);
                match head {
                    "Equal" => off,
                    "Less" => below,
                    _ => below && off,
                }
            }
            _ => false,
        }
    }

    // The sign of f along the range. None if that does not settle
    pub fn signs(&self, f: &Expr, depth: usize) -> Option<Signs> {
        let desk = Desk::new(&[f], &self.facts);
        let r = desk.read(f)?;
        let mut out = same_sign(1, false)?;
        for (side, below) in [(&r.top, false), (&r.bottom, true)] {
            let (n, parts) = side.factor();
            if n.is_zero() {
                return None;
            }
            if negative(&n) {
                out.signs.iter_mut().for_each(|s| *s = -*s);
            }
            for (p, power) in parts {
                let mut one = self.part(&desk.write(&p), depth)?;
                if below && (one.rests || !one.cuts.is_empty()) {
                    return None;
                }
                if power % 2 == 0 {
                    one.signs.fill(1);
                }
                out = self.times(out, one)?;
            }
        }
        Some(out)
    }

    fn times(&self, a: Signs, b: Signs) -> Option<Signs> {
        let mut signs = vec![a.signs[0] * b.signs[0]];
        let mut cuts = vec![];
        let mut left = a.cuts.into_iter().peekable();
        let mut right = b.cuts.into_iter().peekable();
        let (mut i, mut j) = (0, 0);
        loop {
            let (first, second) = match (left.peek(), right.peek()) {
                (None, None) => break,
                (Some(_), None) => (true, false),
                (None, Some(_)) => (false, true),
                (Some(p), Some(q)) if p.near[1] < q.near[0] => (true, false),
                (Some(p), Some(q)) if q.near[1] < p.near[0] => (false, true),
                // Both are 0 at one place, or too close to tell
                (Some(p), Some(q)) => {
                    let e = name::closed_form(
                        &p.at,
                        &name::hints(&[&p.zero, &q.zero], &self.letter),
                        56,
                    )?;
                    if !self.is_zero_at(&p.zero, &e) || !self.is_zero_at(&q.zero, &e) {
                        return None;
                    }
                    (true, true)
                }
            };
            let mut cut = None;
            if second {
                j += 1;
                cut = right.next();
            }
            if first {
                i += 1;
                cut = left.next();
            }
            cuts.push(cut?);
            signs.push(a.signs[i] * b.signs[j]);
        }
        Some(Signs {
            signs,
            cuts,
            rests: a.rests || b.rests,
        })
    }

    pub fn is_zero_at(&self, f: &Expr, place: &Expr) -> bool {
        matches!(
            is_zero_expr(&f.swap(&self.letter, place), &Facts::default()),
            Verdict::Proven
        )
    }

    // The same for a formula that does not split any further
    fn part(&self, e: &Expr, depth: usize) -> Option<Signs> {
        if !smooth(e) || !gaps(e)?.iter().all(|g| self.clear(g, depth.min(3))) {
            return None;
        }
        match self.facts.sign(e) {
            (1, 1) => return same_sign(1, false),
            (-1, -1) => return same_sign(-1, false),
            (0, 1) => return same_sign(1, true),
            (-1, 0) => return same_sign(-1, true),
            _ => {}
        }
        let whole = range(self.end(true)?, self.end(false)?);
        let r = Tape::new(e, std::slice::from_ref(self.x))
            .ok()?
            .run(&[whole], &mut vec![]);
        // 1 + Sin[x] is never below 0, though it gets there again and again
        let mut rests = None;
        if r.solid && (r.lo >= 0.0 || r.hi <= 0.0) {
            rests = same_sign(if r.lo >= 0.0 { 1 } else { -1 }, !r.off);
        }
        if r.off && rests.is_some() {
            return rests;
        }
        let wave = |p: &Expr| matches!(p.head(), "Sin" | "Cos" | "Tan").then(|| int(1));
        let only_waves = !e.swap_with(&mut |p| wave(p)).has(&self.letter);
        if depth == 0 || Instant::now() > self.until || only_waves && whole.width().is_infinite() {
            return rests;
        }
        if let Some(found) = self.search(e) {
            return Some(found);
        }
        self.by_slope(e, depth).or(rests)
    }

    // The signs of e from where its slope turns
    fn by_slope(&self, e: &Expr, depth: usize) -> Option<Signs> {
        let (e, over, slope) = self.slope(e, depth)?;
        let mut posts = vec![self.at_end(&e, true)];
        for c in &slope.cuts {
            posts.push(Some(self.at_turn(&e, c)?));
        }
        posts.push(self.at_end(&e, false));
        let mut signs = vec![];
        let mut cuts = vec![];
        for (i, way) in slope.signs.iter().enumerate() {
            let (left, right) = (posts[i], posts[i + 1]);
            let turn = i.checked_sub(1).map(|k| &slope.cuts[k]);
            let touches = turn.is_some() && left == Some(0);
            if touches && let Some(c) = turn {
                cuts.push(Cut {
                    at: c.at.clone(),
                    near: c.near,
                    zero: e.clone(),
                });
            }
            // Going up from one of them to the other
            let (from, to) = if *way > 0 {
                (left, right)
            } else {
                (right, left)
            };
            let mut here = vec![];
            if matches!(from, Some(0 | 1)) {
                here.push(1);
            } else if matches!(to, Some(0 | -1)) {
                here.push(-1);
            } else {
                let a = match turn {
                    Some(c) => c.near[1],
                    None => self.end(true)?,
                };
                let b = match slope.cuts.get(i) {
                    Some(c) => c.near[0],
                    None => self.end(false)?,
                };
                cuts.push(self.crossing(&e, [a, b], *way)?);
                here.extend([-way, *way]);
            }
            // Past a turn that is not at 0 it goes on with the sign it had
            if turn.is_some() && !touches {
                here.remove(0);
            }
            signs.extend(here);
        }
        if over < 0 {
            signs.iter_mut().for_each(|s| *s = -*s);
        }
        Some(Signs {
            signs,
            cuts,
            rests: false,
        })
    }

    // The signs of the slope of e. Dividing e by one of its terms first can leave a far simpler slope, and
    // changes nothing about where it is 0. Gives what was used, and the sign of what it was divided by
    fn slope(&self, e: &Expr, depth: usize) -> Option<(Expr, i32, Signs)> {
        let mut ways: Vec<(usize, Expr, i32, Expr)> = vec![];
        let mut tried = vec![];
        let mut by = vec![int(1)];
        by.extend(e.terms().iter().map(|t| t.split_number().1));
        for m in by {
            let sign = match self.facts.sign(&m) {
                (1, 1) => 1,
                (-1, -1) => -1,
                _ => continue,
            };
            if tried.contains(&m) || tried.len() > 5 {
                continue;
            }
            let part = expand(&(e / &m));
            tried.push(m);
            let slope = diff(&part, &self.letter);
            let Some(left) = self.unknown(&slope) else {
                continue;
            };
            ways.push((left, part, sign, slope));
            if left == 0 {
                break;
            }
        }
        ways.sort_by_key(|w| w.0);
        for (_, part, sign, slope) in ways.into_iter().take(2) {
            if let Some(s) = self.signs(&slope, depth - 1) {
                return Some((part, sign, s));
            }
        }
        None
    }

    // How much is left of a formula once the parts with a known sign are gone
    fn unknown(&self, f: &Expr) -> Option<usize> {
        let desk = Desk::new(&[f], &self.facts);
        let r = desk.read(f)?;
        let mut size = 0;
        for side in [&r.top, &r.bottom] {
            for (p, _) in side.factor().1 {
                let e = desk.write(&p);
                if self.facts.sign(&e) == (-1, 1) {
                    size += weight(&e);
                }
            }
        }
        Some(size)
    }

    // Between plain limits every crossing can be found at once, unless it only touches 0 somewhere
    fn search(&self, e: &Expr) -> Option<Signs> {
        let [Some(a), Some(b)] = self.ends else {
            return None;
        };
        let (lo, hi) = (self.end(true)?, self.end(false)?);
        let real = Real::new(400);
        let mut found = isolate(e, self.x, lo.next_down(), hi.next_up())?;
        // An end is not between the ends
        for end in [a, b] {
            let place = settled(end, &Point::new(), 110)?;
            let close = real.float(1e-90 * plain(&place).abs().max(1e-200));
            let at_end = |v: &Big| {
                let gap = v - &place;
                gap < close && -gap < close
            };
            if found.iter().any(at_end) && !self.is_zero_at(e, end) {
                return None;
            }
            found.retain(|v| !at_end(v));
        }
        found.retain(|v| *v > real.float(lo) && *v < real.float(hi));
        found.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let mut cuts = vec![];
        for v in found {
            cuts.push(self.cut(e, v)?);
        }
        let mut out = Signs {
            signs: vec![],
            cuts,
            rests: false,
        };
        for i in 0..=out.cuts.len() {
            let s = self.sign_at(e, self.inside(&out, i)?)?;
            out.signs.push(s);
        }
        (!out.signs.contains(&0)).then_some(out)
    }

    // Every place where f is 0, ends included. None if one may be missing
    pub fn roots(&self, f: &Expr) -> Option<Vec<Big>> {
        if !self.covers(f) {
            return None;
        }
        let found = self.signs(f, 9).filter(|s| !s.rests)?;
        let mut out: Vec<Big> = found.cuts.into_iter().map(|c| c.at).collect();
        for end in self.ends.into_iter().flatten() {
            if self.is_zero_at(f, end) {
                out.push(settled(end, &Point::new(), 110)?);
            }
        }
        Some(out)
    }

    // A plain number inside this piece
    pub fn inside(&self, found: &Signs, i: usize) -> Option<f64> {
        let from = match i.checked_sub(1) {
            Some(k) => found.cuts[k].near[1],
            None => self.end(true)?,
        };
        let to = match found.cuts.get(i) {
            Some(c) => c.near[0],
            None => self.end(false)?,
        };
        Some(range(from, to).middle())
    }

    fn end(&self, low: bool) -> Option<f64> {
        match self.ends[usize::from(!low)] {
            Some(e) => Some(plain(&settled(e, &Point::new(), 40)?)),
            None if low => Some(f64::NEG_INFINITY),
            None => Some(f64::INFINITY),
        }
    }

    fn sign_at(&self, e: &Expr, x: f64) -> Option<i32> {
        let at = Point::from([(self.x.clone(), Real::new(400).float(x))]);
        let v = settled(e, &at, 40)?;
        Some(if is_zero(&v) {
            0
        } else if is_neg(&v) {
            -1
        } else {
            1
        })
    }

    // A place known to many digits, with a number close to it on either side
    fn cut(&self, e: &Expr, at: Big) -> Option<Cut> {
        let x = plain(&at);
        let near = [x.next_down().next_down(), x.next_up().next_up()];
        let (a, b) = (self.sign_at(e, near[0])?, self.sign_at(e, near[1])?);
        (a * b < 0).then(|| Cut {
            at,
            near,
            zero: e.clone(),
        })
    }

    // The sign e has, or heads for, at one end
    fn at_end(&self, e: &Expr, low: bool) -> Option<i32> {
        let end = self.ends[usize::from(!low)];
        let far = sym("Infinity");
        let to = match end {
            Some(end) => {
                let mut real = Real::new(400);
                let has_value = gaps(e)?
                    .iter()
                    .all(|g| real.holds(&g.swap(&self.letter, end), &Point::new()) == Some(false));
                if has_value && let Some(s) = exact_sign(&e.swap(&self.letter, end)) {
                    return Some(s);
                }
                end.clone()
            }
            None if low => -far,
            None => far,
        };
        let v = limit(e, &self.letter, &to, low, &self.facts)?;
        if near_limit(e, &self.letter, &to, low, &v, &self.facts) != Some(true) {
            return None;
        }
        if v.infinite() {
            return Some(if v.leading_minus() { -1 } else { 1 });
        }
        exact_sign(&v)
    }

    // The sign where the slope is 0. The digits that are missing hardly move it there
    fn at_turn(&self, e: &Expr, c: &Cut) -> Option<i32> {
        let v = settled(e, &Point::from([(self.x.clone(), c.at.clone())]), 40)?;
        let tape = Tape::new(e, std::slice::from_ref(self.x)).ok()?;
        let mut seen = vec![];
        let r = tape.run(&[range(c.near[0], c.near[1])], &mut seen);
        if r.solid
            && let Some(s) = tape.slopes(&seen, 1)
        {
            let reach = s[0].hi.abs().max(s[0].lo.abs()) * (c.near[1] - c.near[0]);
            if plain(&v).abs() > reach {
                return Some(if is_neg(&v) { -1 } else { 1 });
            }
        }
        let place = name::closed_form(&c.at, &name::hints(&[e, &c.zero], &self.letter), 56)?;
        (self.is_zero_at(&c.zero, &place) && self.is_zero_at(e, &place)).then_some(0)
    }

    // The one place where e goes through 0, given that it only rises or only falls from a to b
    fn crossing(&self, e: &Expr, [mut a, mut b]: [f64; 2], way: i32) -> Option<Cut> {
        let mut real = Real::new(420);
        let mut met = [false; 2];
        for _ in 0..2400 {
            let m = range(a, b).middle();
            if m <= a || m >= b {
                return None;
            }
            match self.sign_at(e, m) {
                Some(0) => return self.cut(e, real.float(m)),
                Some(s) if s == way => (b, met[1]) = (m, true),
                Some(_) => (a, met[0]) = (m, true),
                // Too large to work out
                None if !met[1] => b = m,
                None if !met[0] => a = m,
                None => return None,
            }
            if met != [true, true] || b - a > 1e-3 * a.abs().max(b.abs()) {
                continue;
            }
            let mut at = Point::from([(self.x.clone(), real.float(m))]);
            if settle_on(std::slice::from_ref(e), &mut at, &mut real)
                && at[self.x] > real.float(a)
                && at[self.x] < real.float(b)
            {
                return self.cut(e, at.remove(self.x)?);
            }
        }
        None
    }
}
