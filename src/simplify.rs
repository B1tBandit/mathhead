use super::{
    calculus::diff,
    equal::{always_zero, is_whole},
    expr::{
        Call, Expr, Name, Num, Sym, add, call, expand, gcd, int, mul, negative, nonneg, positive,
        pow, ratio, raw, small, sym,
    },
    pieces::{Miss, first_miss, too_many},
    poly::{self, Poly},
    real::{Big, FINE, Point, Real, is_neg, is_zero, plain, settled, size},
};
use dashu::{base::Abs, integer::UBig, rational::RBig};
use std::collections::{BTreeMap, BTreeSet};

// What the question says about its letters
#[derive(Clone, Default, Debug)]
pub struct Facts {
    // Each is above 0, or at least 0 when the mark is false
    pub above: Vec<(Expr, bool)>,
    pub zero: Vec<Expr>,
    pub not_zero: Vec<Expr>,
    pub whole: BTreeSet<Name>,
    // Angles that stay whole in the formula at hand
    lone: BTreeSet<Expr>,
    // Powers in the formula at hand, as base and exponent
    powers: Vec<(Expr, Expr)>,
}

// The lowest and highest sign a value can have. (0, 1) means it is never below 0.
pub type Signs = (i8, i8);

// One end of a letter's range, and whether the end itself is left out
pub type Edge = Option<(RBig, bool)>;

impl Facts {
    pub fn learn(&mut self, e: &Expr) {
        let Call(head, args) = e else { return };
        match &**head {
            "And" | "List" => args.iter().for_each(|a| self.learn(a)),
            "Less" | "LessEqual" => {
                let strict = &**head == "Less";
                self.above.push((&args[1] - &args[0], strict));
                // Abs[x] < 1 keeps x below 1 and above -1
                if args[0].is("Abs") {
                    let x = &args[0].args()[0];
                    self.above.push((&args[1] - x, strict));
                    self.above.push((&args[1] + x, strict));
                }
            }
            "Equal" => self.zero.push(&args[0] - &args[1]),
            "Unequal" => self.not_zero.push(&args[0] - &args[1]),
            "Element" if args[1].is_sym("Integers") => {
                if let Sym(name) = &args[0] {
                    self.whole.insert(name.clone());
                }
            }
            _ => {}
        }
    }

    pub fn with(&self, e: &Expr) -> Facts {
        let mut out = self.clone();
        out.learn(e);
        out
    }

    // A sum or a product only has a value where each power in it has one. So next to x^y, y is above 0
    // where x is 0. Next to 1/x, x is not 0
    fn learn_powers(&mut self, all: &[&Expr]) {
        fn find(e: &Expr, out: &mut BTreeSet<(Expr, Expr)>) {
            if e.is("Power") {
                out.insert(e.base_power());
            }
            if matches!(e.head(), "Plus" | "Times" | "Power") {
                e.args().iter().for_each(|a| find(a, out));
            }
        }
        let mut found = BTreeSet::new();
        for e in all.iter().copied().chain(&self.zero) {
            find(e, &mut found);
        }
        if found.iter().all(|p| p.1.num().is_some()) {
            return;
        }
        // The rules would bring their own powers along, over and over
        let bare = Facts {
            zero: vec![],
            ..self.clone()
        };
        let found: BTreeSet<(Expr, Expr)> = found
            .iter()
            .map(|(b, k)| (basics(b, &bare), basics(k, &bare)))
            .collect();
        for (b, k) in &found {
            // Both would have to be above 0. So the base is not 0 there, and neither is a factor of it
            if !found.iter().any(|(c, j)| {
                if b != c {
                    return false;
                }
                let sum = k + j;
                !wide_exponent(&sum) && self.sign(&sum).1 <= 0
            }) {
                continue;
            }
            let desk = Desk::new(&[b], &bare);
            let Some(f) = desk.read(b) else { continue };
            for (q, _) in f.top.factor().1 {
                let part = desk.write(&q);
                if part.num().is_none() && !self.not_zero.contains(&part) {
                    self.not_zero.push(part);
                }
            }
        }
        let old = std::mem::take(&mut self.powers);
        for (b, k) in old.into_iter().chain(found) {
            let Some((k, _, _)) = loosen(&b, &k, self) else {
                continue;
            };
            let p = (b, k);
            if p.1.num().is_none() && !self.powers.contains(&p) {
                self.powers.push(p);
            }
        }
        // One that the others make up is not needed
        let mut i = 0;
        while i < self.powers.len() {
            let p = self.powers.remove(i);
            if make_up(&p.0, &p.1, self).is_none() {
                self.powers.insert(i, p);
                i += 1;
            }
        }
    }

    pub fn condition(&self) -> Vec<Expr> {
        let mut out = vec![];
        for (e, strict) in &self.above {
            out.push(raw(
                if *strict { "Less" } else { "LessEqual" },
                vec![int(0), e.clone()],
            ));
        }
        for e in &self.zero {
            out.push(raw("Equal", vec![e.clone(), int(0)]));
        }
        for e in &self.not_zero {
            out.push(raw("Unequal", vec![e.clone(), int(0)]));
        }
        out
    }

    // Plain number limits of one letter
    pub fn limits(&self, x: &Name) -> (Edge, Edge) {
        let letter = Sym(x.clone());
        let (mut lo, mut hi): (Edge, Edge) = (None, None);
        for (e, strict) in &self.above {
            let mut rest = RBig::ZERO;
            let mut slope = RBig::ZERO;
            let mut simple = true;
            for t in e.terms() {
                let (n, part) = t.split_number();
                if part == letter {
                    slope = n;
                } else if let Num(n) = &t {
                    rest = n.clone();
                } else {
                    simple = false;
                }
            }
            if !simple || slope.is_zero() {
                continue;
            }
            let edge = -rest / &slope;
            if slope > RBig::ZERO {
                if lo
                    .as_ref()
                    .is_none_or(|l| edge > l.0 || edge == l.0 && *strict)
                {
                    lo = Some((edge, *strict));
                }
            } else if hi
                .as_ref()
                .is_none_or(|h| edge < h.0 || edge == h.0 && *strict)
            {
                hi = Some((edge, *strict));
            }
        }
        (lo, hi)
    }

    pub fn is_positive(&self, e: &Expr) -> bool {
        self.sign(e) == (1, 1)
    }

    pub fn is_negative(&self, e: &Expr) -> bool {
        self.sign(e) == (-1, -1)
    }

    pub fn is_nonneg(&self, e: &Expr) -> bool {
        self.sign(e).0 >= 0
    }

    pub fn is_not_zero(&self, e: &Expr) -> bool {
        let s = self.sign(e);
        s.0 > 0
            || s.1 < 0
            || self
                .not_zero
                .iter()
                .any(|f| multiple(e, f).is_some_and(|n| !n.is_zero()))
            || e.is("Times") && e.args().iter().all(|f| self.is_not_zero(f))
            // 1/x is never 0 where it has a value
            || e.is("Power") && e.args()[1].num().is_some_and(negative)
            || (e.is("Power") || e.is("Abs")) && self.is_not_zero(&e.args()[0])
    }

    pub fn sign(&self, e: &Expr) -> Signs {
        self.sign_deep(e, 0)
    }

    fn sign_deep(&self, e: &Expr, depth: usize) -> Signs {
        let known = self.quick_sign(e, depth);
        if known == (-1, 1)
            && e.letters().is_empty()
            && let Some(v) = settled(e, &Point::new(), 20)
            && !is_zero(&v)
        {
            return if is_neg(&v) { (-1, -1) } else { (1, 1) };
        }
        if known != (-1, 1) || depth > 3 || !(e.is("Plus") || e.is("Times")) {
            return known;
        }
        // x - y at most 0 and at least 0 is 0
        let mut both = (-1, 1);
        for (f, strict) in &self.above {
            if let Some(n) = multiple(e, f) {
                if n > RBig::ZERO {
                    both.0 = both.0.max(i8::from(*strict));
                } else {
                    both.1 = both.1.min(-i8::from(*strict));
                }
            }
        }
        if both != (-1, 1) {
            return both;
        }
        for (f, strict) in &self.above {
            let low = if *strict { 1 } else { 0 };
            // v^2/g - d above 0 says the same about v^2 - d g, once the sign of g is known
            if depth < 3
                && let Some((top, bottom)) = over(f)
                && let Some(n) = multiple(e, &top)
            {
                let s = self.sign_deep(&(bottom * Num(n)), depth + 1);
                if s.0 > 0 {
                    return (low, 1);
                }
                if s.1 < 0 {
                    return (-1, -low);
                }
            }
        }
        if let Some(known) = self.angle_sign(e, depth) {
            return known;
        }
        // 1 - Abs[u] is the lower of 1 - u and 1 + u. Each split takes one Abs away, so it always ends
        for t in e.terms() {
            let (n, part) = t.split_number();
            if part.is("Abs") {
                let rest = e - &t;
                let turn = Num(n.clone()) * &part.args()[0];
                let (p, q) = (
                    self.sign_deep(&(&rest + &turn), depth),
                    self.sign_deep(&(rest - turn), depth),
                );
                return if n > RBig::ZERO {
                    (p.0.max(q.0), p.1.max(q.1))
                } else {
                    (p.0.min(q.0), p.1.min(q.1))
                };
            }
        }
        // Floor[u] stays above u - 1 and never passes u, so the sum lies between two others without it
        for (t, part) in e.terms().iter().flat_map(|t| {
            let parts = t.factors().into_iter();
            parts.map(move |p| (t, p))
        }) {
            let ([down, up], [above, below]) = match (part.head(), part.args()) {
                ("Floor", [_]) => ([int(-1), int(0)], [true, false]),
                ("Ceiling", [_]) => ([int(0), int(1)], [false, true]),
                ("Round", [_]) => ([ratio(-1, 2), ratio(1, 2)], [false, false]),
                _ => continue,
            };
            let (rest, times) = (e - t, t / &part);
            let way = self.sign_deep(&times, depth + 1);
            if way.0 != way.1 {
                continue;
            }
            let side = |by: Expr| {
                let whole = expand(&(&rest + &times * (&part.args()[0] + by)));
                self.sign_deep(&whole, depth)
            };
            let mut ends = [(side(down), above), (side(up), below)];
            if way.0 < 0 {
                ends.reverse();
            }
            let [(low, above), (high, below)] = ends;
            let known = (
                if low.0 == 0 && above { 1 } else { low.0 },
                if high.1 == 0 && below { -1 } else { high.1 },
            );
            if known != (-1, 1) {
                return known;
            }
        }
        if e.letters().is_empty() {
            return match settled(e, &Point::new(), 30) {
                Some(v) if is_neg(&v) => (-1, -1),
                Some(v) if !is_zero(&v) => (1, 1),
                _ => (-1, 1),
            };
        }
        // A product shows its sign once it is in factors
        let desk = Desk::new(&[e], &with_lone(e, &Facts::default()));
        let Some(f) = desk.read(e) else {
            return (-1, 1);
        };
        if f.top.is_zero() {
            return (0, 0);
        }
        let (n, tops) = f.top.factor();
        let (m, bottoms) = f.bottom.factor();
        let mut out: Signs = if n * m < RBig::ZERO { (-1, -1) } else { (1, 1) };
        for (p, k) in tops.iter().chain(&bottoms) {
            let part = desk.write(p);
            let mut s = if part == *e || tops.len() + bottoms.len() == 1 && *k == 1 {
                self.shifted_sign(&part)
            } else {
                self.sign_deep(&part, depth + 1)
            };
            if s == (-1, 1) {
                s = self.shifted_sign(&part);
            }
            if s == (-1, 1) {
                s = self.bowl_sign(&desk, p, depth);
            }
            if k % 2 == 0 {
                s = if s.0 > 0 || s.1 < 0 { (1, 1) } else { (0, 1) };
            }
            out = product(out, s);
        }
        out
    }

    // A quadratic that never crosses 0, such as x^2 + x y + y^2
    fn bowl_sign(&self, desk: &Desk, p: &Poly, depth: usize) -> Signs {
        for i in 0..desk.letters.len() {
            if p.degree(i) != 2 {
                continue;
            }
            let c = p.coeffs(i);
            let opens = self.sign_deep(&desk.write(&c[2]), depth + 1);
            if opens != (1, 1) && opens != (-1, -1) {
                continue;
            }
            let room = c[2].mul(&c[0]).scale(&4.into()).sub(&c[1].mul(&c[1]));
            let gap = self.sign_deep(&desk.write(&room), depth + 1).0;
            if gap >= 0 {
                return if opens.0 > 0 { (gap, 1) } else { (-1, -gap) };
            }
        }
        (-1, 1)
    }

    // Pi/2 - ArcSin[u], 1 - Tanh[u] and the like: some functions only reach so far
    fn angle_sign(&self, e: &Expr, depth: usize) -> Option<Signs> {
        let pi = sym("Pi");
        let (mut turns, mut ones) = (RBig::ZERO, RBig::ZERO);
        let (mut slope, mut angle) = (RBig::ZERO, None);
        for t in e.terms() {
            let (n, part) = t.split_number();
            if part == pi {
                turns = n;
            } else if t.num().is_some() {
                ones = n;
            } else if matches!(part.head(), "ArcSin" | "ArcCos" | "ArcTan" | "Tanh" | "Erf")
                && part.args().len() == 1
                && angle.is_none()
            {
                slope = n;
                angle = Some(part);
            } else {
                return None;
            }
        }
        let angle = angle?;
        let u = &angle.args()[0];
        let flat = matches!(angle.head(), "Tanh" | "Erf");
        let (rest, other) = if flat { (ones, turns) } else { (turns, ones) };
        if !other.is_zero() {
            return None;
        }
        let half = RBig::from_parts(1.into(), if flat { 1u32 } else { 2u32 }.into());
        // Where it starts and ends, as shares of Pi for an angle, and whether it can get there
        let side = self.sign_deep(u, depth);
        let below = self.sign_deep(&(int(1) - u), depth).0 > 0;
        let above = self.sign_deep(&(int(1) + u), depth).0 > 0;
        let (mut lo, mut hi) = match angle.head() {
            "ArcCos" => ((RBig::ZERO, below), (RBig::ONE, above)),
            "ArcSin" => ((-&half, above), (half.clone(), below)),
            _ => ((-&half, true), (half.clone(), true)),
        };
        // Its middle is where u is 0
        let middle = if angle.is("ArcCos") { half } else { RBig::ZERO };
        let rises = !angle.is("ArcCos");
        if side.0 >= 0 {
            *if rises { &mut lo } else { &mut hi } = (middle.clone(), side.0 > 0);
        }
        if side.1 <= 0 {
            *if rises { &mut hi } else { &mut lo } = (middle, side.1 < 0);
        }
        let mut ends = [lo, hi].map(|(at, open)| (&rest + &slope * at, open));
        if slope < RBig::ZERO {
            ends.reverse();
        }
        let [(low, low_open), (high, high_open)] = ends;
        let sign = |x: &RBig, open: bool, inside: i8| match x.cmp(&RBig::ZERO) {
            std::cmp::Ordering::Equal => {
                if open {
                    inside
                } else {
                    0
                }
            }
            o => o as i8,
        };
        Some((sign(&low, low_open, 1), sign(&high, high_open, -1)))
    }

    fn quick_sign(&self, e: &Expr, depth: usize) -> Signs {
        if positive(e) {
            return (1, 1);
        }
        match e {
            Num(n) if n.is_zero() => return (0, 0),
            Num(_) => return (-1, -1),
            Sym(s) => {
                let (lo, hi) = self.limits(s);
                let apart = self.not_zero.contains(e);
                let mut known = (-1, 1);
                if let Some((n, strict)) = lo {
                    if n > RBig::ZERO || n.is_zero() && (strict || apart) {
                        known.0 = 1;
                    } else if n.is_zero() {
                        known.0 = 0;
                    }
                }
                if let Some((n, strict)) = hi {
                    if n < RBig::ZERO || n.is_zero() && (strict || apart) {
                        known.1 = -1;
                    } else if n.is_zero() {
                        known.1 = 0;
                    }
                }
                if known != (-1, 1) {
                    return known;
                }
                // y > x > 0 makes y positive too
                for (f, strict) in &self.above {
                    let rest = e - f;
                    if depth < 5 && f.terms().contains(e) && self.sign_deep(&rest, depth + 2).0 >= 0
                    {
                        let low = self.sign_deep(&rest, depth + 2).0;
                        return (i8::from(*strict || low > 0), 1);
                    }
                }
            }
            Call(head, args) => match &**head {
                "Times" => {
                    let mut out = (1, 1);
                    for a in args {
                        out = product(out, self.sign_deep(a, depth + 1));
                    }
                    return out;
                }
                "Plus" => {
                    let (mut lo, mut hi) = (0i8, 0i8);
                    let (mut never_down, mut never_up) = (true, true);
                    for a in args {
                        let s = self.quick_sign(a, depth + 1);
                        never_down &= s.0 >= 0;
                        never_up &= s.1 <= 0;
                        lo = lo.max(s.0);
                        hi = hi.min(s.1);
                    }
                    return (
                        if never_down { lo } else { -1 },
                        if never_up { hi } else { 1 },
                    );
                }
                "Power" => {
                    let s = self.sign_deep(&args[0], depth + 1);
                    if s == (1, 1) {
                        return s;
                    }
                    return match args[1].whole() {
                        Some(k) if k % 2 == 0 => (i8::from(s.1 < 0), 1),
                        Some(_) => s,
                        // (-2)^k is below 0 where k is odd
                        None if s.0 < 0 && args[1].num().is_none_or(|n| n.is_int()) => (-1, 1),
                        None => (0, 1),
                    };
                }
                "Abs" => {
                    let s = self.sign_deep(&args[0], depth + 1);
                    return (i8::from(s.0 > 0 || s.1 < 0), 1);
                }
                "Log" => return self.sign_deep(&(&args[0] - int(1)), depth + 1),
                "ArcCos" => {
                    let below = self.sign_deep(&(int(1) - &args[0]), depth + 1);
                    return (i8::from(below.0 > 0), 1);
                }
                "ArcTan" | "ArcSin" | "Sinh" | "Tanh" | "Erf" | "ArcSinh" if args.len() == 1 => {
                    return self.sign_deep(&args[0], depth + 1);
                }
                _ if nonneg(e) => return (0, 1),
                _ => {}
            },
            _ => {}
        }
        (-1, 1)
    }

    // Measure each letter from one of its limits. If every coefficient then has one sign, so has the whole.
    fn shifted_sign(&self, e: &Expr) -> Signs {
        let letters: Vec<Name> = e.letters().into_iter().collect();
        if letters.len() > 4 {
            return (-1, 1);
        }
        let mut choices: Vec<Vec<(Expr, bool)>> = vec![];
        for x in &letters {
            let (lo, hi) = self.limits(x);
            let mut c = vec![];
            if let Some((n, strict)) = lo {
                c.push((Num(n) + Sym(x.clone()), strict));
            }
            if let Some((n, strict)) = hi {
                c.push((Num(n) - Sym(x.clone()), strict));
            }
            if c.is_empty() {
                c.push((Sym(x.clone()), false));
            }
            choices.push(c);
        }
        let mut pick = vec![0; letters.len()];
        loop {
            let pairs: Vec<(Expr, Expr)> = letters
                .iter()
                .enumerate()
                .map(|(i, x)| (Sym(x.clone()), choices[i][pick[i]].0.clone()))
                .collect();
            let strict: BTreeSet<&Name> = letters
                .iter()
                .enumerate()
                .filter(|(i, _)| choices[*i][pick[*i]].1)
                .map(|(_, x)| x)
                .collect();
            let bounded: BTreeSet<&Name> = letters
                .iter()
                .enumerate()
                .filter(|(i, _)| {
                    choices[*i][pick[*i]].0 != Sym(letters[*i].clone()) || {
                        self.limits(&letters[*i]).0.is_some()
                    }
                })
                .map(|(_, x)| x)
                .collect();
            // Plain numbers such as Pi/2 - 1 count as one
            let (mut fixed, mut open) = (vec![], vec![]);
            let moved = expand(&e.swap_all(&pairs));
            if moved.is_zero() {
                return (0, 0);
            }
            for t in moved.terms() {
                if t.letters().is_empty() {
                    &mut fixed
                } else {
                    &mut open
                }
                .push(t);
            }
            let (mut up, mut down, mut solid) = (true, true, false);
            if fixed.len() > 1 {
                match settled(&add(std::mem::take(&mut fixed)), &Point::new(), 30) {
                    Some(v) if is_zero(&v) => {}
                    Some(v) => (up, down, solid) = (!is_neg(&v), is_neg(&v), true),
                    None => (up, down) = (false, false),
                }
            }
            open.extend(fixed);
            for t in open {
                let (n, rest) = t.split_number();
                let good = rest.factors().iter().all(|f| {
                    let (b, k) = f.base_power();
                    positive(f)
                        || nonneg(f)
                        || matches!(&b, Sym(s) if bounded.contains(s)) && k.num().is_some()
                });
                if !good {
                    up = false;
                    down = false;
                    break;
                }
                let above = rest.factors().iter().all(|f| {
                    positive(f) || matches!(f.base_power().0, Sym(ref s) if strict.contains(s))
                });
                solid |= above;
                if n > RBig::ZERO {
                    down = false;
                } else {
                    up = false;
                }
            }
            if up {
                return (i8::from(solid), 1);
            }
            if down {
                return (-1, -i8::from(solid));
            }
            // The next combination of limits
            let mut i = 0;
            loop {
                if i == pick.len() {
                    return (-1, 1);
                }
                pick[i] += 1;
                if pick[i] < choices[i].len() {
                    break;
                }
                pick[i] = 0;
                i += 1;
            }
        }
    }

    // A sample that fits the equations among the facts closely enough to tell a number from 0
    pub fn fine_sample(&self, letters: &BTreeSet<Name>, seed: u64) -> Option<Point> {
        let mut at = self.sample(letters, seed)?;
        if !self.zero.is_empty() {
            let mut real = Real::new(3 * FINE);
            for v in at.values_mut() {
                *v = v.clone().with_precision(real.bits).value();
            }
            if !settle_on(&self.zero, &mut at, &mut real) {
                return None;
            }
        }
        Some(at)
    }

    // A point that fits every fact, for trying a formula out.
    // The first seeds go through both signs of every letter, and through small and large values
    pub fn sample(&self, letters: &BTreeSet<Name>, seed: u64) -> Option<Point> {
        let mut all = letters.clone();
        for c in self.condition() {
            all.extend(c.letters());
        }
        let mut dice = Dice(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
        let bits = 400;
        let mut real = Real::new(bits);
        for attempt in 0..300 {
            let mut at = Point::new();
            let turn = seed as usize - 1 + attempt;
            let size = [2.0, 5.0, 0.6, 14.0][turn / 2 % 4] * (1.0 + attempt as f64 / 30.0);
            for (i, x) in all.iter().enumerate() {
                let (lo, hi) = self.limits(x);
                let u = dice.next();
                let v = match (lo, hi) {
                    (Some((a, _)), Some((b, _))) => {
                        let (a, b) = (a.to_f64().value(), b.to_f64().value());
                        a + (b - a) * u
                    }
                    (Some((a, _)), None) => a.to_f64().value() + 0.1 + size * u,
                    (None, Some((b, _))) => b.to_f64().value() - 0.1 - size * u,
                    _ if turn >> i.min(60) & 1 == 0 => size * (0.05 + u),
                    _ => -size * (0.05 + u),
                };
                let v = if self.whole.contains(x) { v.round() } else { v };
                at.insert(x.clone(), real.float(v));
            }
            if !self.zero.is_empty() && !settle_on(&self.zero, &mut at, &mut real) {
                continue;
            }
            if self
                .condition()
                .iter()
                .all(|c| real.holds(c, &at) == Some(true))
            {
                return Some(at);
            }
        }
        None
    }
}

// A formula with fractions in it as one top over one bottom
fn over(f: &Expr) -> Option<(Expr, Expr)> {
    let down = |e: &Expr| e.is("Power") && e.args()[1].num().is_some_and(negative);
    if !f.terms().iter().any(|t| t.factors().iter().any(down)) {
        return None;
    }
    let desk = Desk::new(&[f], &Facts::default());
    let f = desk.read(f)?;
    Some((expand(&desk.write(&f.top)), desk.write(&f.bottom)))
}

// The number n with e == n f, term by term
pub fn multiple(e: &Expr, f: &Expr) -> Option<RBig> {
    let (p, q) = (e.terms(), f.terms());
    if p.len() != q.len() {
        return None;
    }
    let mut out = None;
    for a in p {
        let (n, part) = a.split_number();
        let (m, _) = q.iter().map(|b| b.split_number()).find(|b| b.1 == part)?;
        if m.is_zero() {
            return None;
        }
        let share = n / m;
        if *out.get_or_insert(share.clone()) != share {
            return None;
        }
    }
    out
}

fn product(a: Signs, b: Signs) -> Signs {
    let all = [a.0 * b.0, a.0 * b.1, a.1 * b.0, a.1 * b.1];
    (*all.iter().min().unwrap(), *all.iter().max().unwrap())
}

pub struct Dice(pub u64);

impl Dice {
    pub fn next(&mut self) -> f64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) as f64 / (1u64 << 53) as f64
    }
}

// The size of the largest parts that a value is made of. A value far below them is only what rounding left over
pub fn parts(e: &Expr, at: &Point, real: &mut Real) -> isize {
    let whole = |e: &Expr, real: &mut Real| match real.value(e, at) {
        Some(v) if !is_zero(&v) => size(&v),
        _ => -(1 << 60),
    };
    let args = e.args();
    if args.is_empty() {
        return whole(e, real);
    }
    if e.is("Times") {
        return args
            .iter()
            .fold(0, |all: isize, a| all.saturating_add(parts(a, at, real)));
    }
    if e.is("Plus") {
        return args.iter().map(|a| parts(a, at, real)).max().unwrap();
    }
    let mut out = whole(e, real);
    for (i, a) in args.iter().enumerate() {
        if a.letters().is_empty() {
            continue;
        }
        // What a change of the input does to the value
        let mut step = 0;
        if args.len() == 1 || e.is("Power") {
            let t = sym("t$");
            let mut open = args.to_vec();
            open[i] = t.clone();
            step = whole(&diff(&raw(e.head(), open), &t).swap(&t, a), real);
        }
        out = out.max(step.saturating_add(parts(a, at, real)));
    }
    out
}

// Newton steps that move a point until every expression is 0, as far as these digits can tell
pub fn settle_on(zero: &[Expr], at: &mut Point, real: &mut Real) -> bool {
    let names: Vec<Name> = at
        .keys()
        .filter(|k| zero.iter().any(|e| e.letters().contains(*k)))
        .cloned()
        .collect();
    let slopes: Vec<Vec<Expr>> = zero
        .iter()
        .map(|e| names.iter().map(|n| diff(e, &Sym(n.clone()))).collect())
        .collect();
    let fine = real.bits as isize * 9 / 10;
    let start: Vec<isize> = names.iter().map(|n| size(&at[n])).collect();
    let mut gone = vec![false; names.len()];
    for _ in 0..60 {
        let mut v = vec![];
        let mut done = true;
        for e in zero {
            let Some(x) = real.value(e, at) else {
                return false;
            };
            // 10^-200 (x - 1) is small everywhere, and 0 only where its parts cancel
            done = done && (is_zero(&x) || size(&x) < parts(e, at, real) - fine);
            v.push(x);
        }
        if done {
            return true;
        }
        let mut j = vec![];
        for row in &slopes {
            let mut out = vec![];
            for s in row {
                match real.value(s, at) {
                    Some(x) => out.push(x),
                    None => return false,
                }
            }
            j.push(out);
        }
        // The shortest step: J^T (J J^T)^-1 v
        let n = zero.len();
        let mut m = vec![];
        for a in 0..n {
            let mut row = vec![];
            for b in 0..n {
                let mut sum = real.int(0);
                for k in 0..names.len() {
                    sum += &j[a][k] * &j[b][k];
                }
                row.push(sum);
            }
            row.push(v[a].clone());
            m.push(row);
        }
        let Some(w) = solve_numbers(m) else {
            return false;
        };
        for (k, name) in names.iter().enumerate() {
            let mut step = real.int(0);
            for a in 0..n {
                step += &j[a][k] * &w[a];
            }
            let x = at.get_mut(name).unwrap();
            *x -= step;
            // One that shrinks without end is on its way to 0
            if !gone[k] && size(x) < start[k] - fine {
                *x = real.int(0);
                gone[k] = true;
            }
        }
    }
    false
}

// Gaussian elimination on rows that end with the right side
pub fn solve_numbers(mut m: Vec<Vec<Big>>) -> Option<Vec<Big>> {
    use dashu::base::Abs;
    let n = m.len();
    // A row can be small as a whole, so its numbers are measured against the largest one in it
    let mut whole: Vec<isize> = m
        .iter()
        .map(|r| r[..n].iter().map(size).max().unwrap())
        .collect();
    for c in 0..n {
        let p = (c..n).max_by(|a, b| {
            let (x, y) = (m[*a][c].clone().abs(), m[*b][c].clone().abs());
            let gap = whole[*a] - whole[*b];
            (size(&x) - size(&y))
                .cmp(&gap)
                .then(x.partial_cmp(&y).unwrap())
        })?;
        if is_zero(&m[p][c]) || size(&m[p][c]) < whole[p] - 300 {
            return None;
        }
        m.swap(c, p);
        whole.swap(c, p);
        for r in 0..n {
            if r != c && !is_zero(&m[r][c]) {
                let f = &m[r][c] / &m[c][c];
                for k in c..=n {
                    let part = &f * &m[c][k];
                    m[r][k] -= part;
                }
            }
        }
    }
    Some((0..n).map(|r| &m[r][n] / &m[r][r]).collect())
}

#[derive(Clone, Debug)]
pub struct Frac {
    pub top: Poly,
    pub bottom: Poly,
}

// Turns formulas into fractions of polynomials. A part such as Sin[x] or Sqrt[y] becomes a letter of its own,
// with a rule such as Sin^2 + Cos^2 = 1 next to it.
pub struct Desk {
    facts: Facts,
    letters: Vec<Expr>,
    rules: Vec<Poly>,
    // The steps seen for each power and each angle, with the largest multiple next to each
    units: BTreeMap<(Expr, Expr), Vec<(RBig, RBig)>>,
}

fn angle() -> Expr {
    sym("angle")
}

// 2 a + 4 b is 2 times a + 2 b
fn scaled(e: &Expr) -> (RBig, Expr) {
    let n = e.terms().first().map_or(RBig::ONE, |t| t.split_number().0);
    (n.clone(), expand(&(e / Num(n))))
}

// The facts along with the angles in e that share no part with a different one. a + b splits only where
// a or b also shows up elsewhere
fn with_lone(e: &Expr, facts: &Facts) -> Facts {
    fn gather(e: &Expr, facts: &Facts, out: &mut BTreeSet<Expr>) {
        if matches!(e.head(), "Sin" | "Cos" | "Tan") && e.args().len() == 1 {
            let mut angle = expand(&tidy(&e.args()[0], facts));
            for t in angle.terms() {
                if t.split_number().1.is_sym("Pi") {
                    angle = angle - t;
                }
            }
            out.insert(scaled(&angle).1);
        }
        e.args().iter().for_each(|a| gather(a, facts, out));
    }
    let bare = Facts {
        lone: BTreeSet::new(),
        zero: vec![],
        ..facts.clone()
    };
    let mut out = BTreeSet::new();
    gather(e, &bare, &mut out);
    if out.iter().all(|a| a.terms().len() < 2) {
        return Facts {
            zero: facts.zero.clone(),
            ..bare
        };
    }
    facts.zero.iter().for_each(|z| gather(z, &bare, &mut out));
    let mut uses: BTreeMap<Expr, usize> = BTreeMap::new();
    for a in &out {
        for t in a.terms() {
            *uses.entry(t.split_number().1).or_default() += 1;
        }
    }
    out.retain(|a| a.terms().iter().all(|t| uses[&t.split_number().1] == 1));
    Facts {
        lone: out,
        zero: facts.zero.clone(),
        ..bare
    }
}

fn turn(unit: RBig, m: &Expr) -> Expr {
    expand(&(Num(unit) * m))
}

// The largest power a letter may stand for in one step
const MOST: i64 = 150;

// Count the terms before like ones meet. Even a short exponent such as
// (a + b + c + d + e + f)^26 can take longer to open than the whole question.
fn wide_exponent(e: &Expr) -> bool {
    fn terms(e: &Expr) -> usize {
        let mut n = usize::from(!e.is("Plus"));
        for a in e.args() {
            let width = terms(a);
            n = match e.head() {
                "Plus" => n.saturating_add(width),
                "Times" => n.saturating_mul(width),
                _ => n.max(width),
            };
        }
        if e.is("Power")
            && let Some(k @ 2..=39) = e.args()[1].whole()
        {
            return n.saturating_pow(k as u32);
        }
        n
    }
    terms(e) > 1024
}

// Whole parts of an exponent come off a base that is not 0. Gives what is left with its sign, and those parts
fn loosen(base: &Expr, exponent: &Expr, facts: &Facts) -> Option<(Expr, i64, Expr)> {
    if exponent.num().is_some() {
        return None;
    }
    // A large exponent can still match another one as written.
    if wide_exponent(exponent) {
        return Some((exponent.clone(), 1, int(0)));
    }
    if facts.is_positive(base) {
        return None;
    }
    let exponent = expand(exponent);
    if !facts.is_not_zero(base) {
        return Some((exponent, 1, int(0)));
    }
    let (off, rest): (Vec<Expr>, Vec<Expr>) = exponent
        .terms()
        .into_iter()
        .partition(|t| is_whole(t, facts));
    let rest = add(rest);
    if rest.terms()[0].leading_minus() {
        return Some((expand(&-rest), -1, add(off)));
    }
    Some((rest, 1, add(off)))
}

// The powers in the formula that make up x^k along with a plain number. x^(a + b + 2) is x^a x^b x^2
fn make_up(base: &Expr, k: &Expr, facts: &Facts) -> Option<(Vec<Expr>, Expr)> {
    fn size(k: &Expr) -> RBig {
        let mut out = RBig::ZERO;
        for t in k.terms() {
            if t.num().is_none() {
                out += t.split_number().0.abs();
            }
        }
        out
    }
    fn find(
        k: &Expr,
        powers: &[&Expr],
        any: bool,
        seen: &mut BTreeSet<Expr>,
    ) -> Option<(Vec<Expr>, Expr)> {
        if let Num(n) = k {
            return (any || !negative(n)).then(|| (vec![], k.clone()));
        }
        // After this many tries the power stays in one piece
        if seen.len() >= 200 || !seen.insert(k.clone()) {
            return None;
        }
        for p in powers {
            let left = k - *p;
            if size(&left) <= size(k)
                && let Some((mut parts, n)) = find(&left, powers, any, seen)
            {
                parts.push((*p).clone());
                return Some((parts, n));
            }
        }
        None
    }
    let mut powers = vec![];
    for (b, p) in &facts.powers {
        if b == base {
            powers.push(p);
        }
    }
    find(k, &powers, facts.is_not_zero(base), &mut BTreeSet::new())
}

// x^(y - 1) can have a value at x = 0 where x^y/x has none, and below 0 only the whole exponent has to be
// whole. So just what is safe comes off such a power. Gives the exponents that stay in one piece, on top or
// below, and what comes off. None if the power can be split anywhere
fn split_power(base: &Expr, exponent: &Expr, facts: &Facts) -> Option<(Vec<Expr>, i64, Expr)> {
    let (rest, side, off) = loosen(base, exponent, facts)?;
    if rest.num().is_some() {
        return None;
    }
    let (parts, n) = make_up(base, &rest, facts).unwrap_or((vec![rest], int(0)));
    let parts = parts
        .into_iter()
        .map(|k| raw("Power", vec![base.clone(), k]))
        .collect();
    Some((parts, side, pow(base.clone(), off + int(side) * n)))
}

// A power this high stays in one piece. Written out it would take forever
fn is_high(e: &Expr) -> bool {
    let Some(n) = e.args().get(1).and_then(|k| k.num()) else {
        return false;
    };
    e.is("Power") && n.is_int() && small(n).is_none_or(|k| k.abs() >= 200)
}

// x^-250 as x^250, which then goes in the bottom
fn upright(e: &Expr) -> Expr {
    let k = &e.args()[1];
    let up = if k.num().is_some_and(negative) {
        -k
    } else {
        k.clone()
    };
    raw("Power", vec![e.args()[0].clone(), up])
}

fn within(n: &RBig, step: &RBig, most: i64) -> bool {
    use dashu::base::Abs;
    (n / step).abs() <= RBig::from(most)
}

impl Desk {
    pub fn new(all: &[&Expr], facts: &Facts) -> Desk {
        Desk::build(all, facts, false)
    }

    fn build(all: &[&Expr], facts: &Facts, cos_first: bool) -> Desk {
        let mut desk = Desk {
            facts: facts.clone(),
            letters: vec![],
            rules: vec![],
            units: BTreeMap::new(),
        };
        desk.facts.learn_powers(all);
        let facts = &desk.facts.clone();
        let mut todo: Vec<Expr> = all.iter().map(|e| basics(e, facts)).collect();
        let known: BTreeSet<Name> = todo.iter().flat_map(|e| e.letters()).collect();
        // Rules are read without the other rules, or two of them could call each other forever
        let bare = Facts {
            zero: vec![],
            ..facts.clone()
        };
        let used: Vec<Expr> = facts
            .zero
            .iter()
            .filter(|z| z.letters().iter().any(|l| known.contains(l)))
            .map(|z| basics(z, &bare))
            .collect();
        todo.extend(used.iter().cloned());
        let mut parts = BTreeSet::new();
        for e in &todo {
            desk.collect(e, &mut parts);
        }
        // Each unit is a letter, and roots and angles bring a rule
        let mut rules = vec![];
        let mut steps = vec![];
        for ((base, m), all) in desk.units.clone() {
            for (unit, _) in all {
                steps.push((base.clone(), m.clone(), unit));
            }
        }
        for (base, m, unit) in steps {
            if base == angle() {
                let step = turn(unit, &m);
                let (s, c) = (raw("Sin", vec![step.clone()]), raw("Cos", vec![step]));
                rules.push(pow(s.clone(), int(2)) + pow(c.clone(), int(2)) - int(1));
                parts.insert(s);
                parts.insert(c);
                continue;
            }
            let k = raw("Power", vec![base.clone(), Num(unit.clone()) * &m]);
            if m.is_one() {
                let q = unit.denominator().clone();
                let q = i64::try_from(q).unwrap_or(i64::MAX);
                if q == 1 {
                    continue;
                }
                let up = Num(unit * RBig::from(q));
                if q <= MOST && up.whole().is_some_and(|p| p <= MOST) {
                    rules.push(raw(
                        "Plus",
                        vec![
                            raw("Power", vec![k.clone(), int(q)]),
                            -raw("Power", vec![base.clone(), up]),
                        ],
                    ));
                }
            }
            parts.insert(k);
        }
        for p in parts.clone() {
            if p.is("Abs") {
                rules.push(raw(
                    "Plus",
                    vec![
                        raw("Power", vec![p.clone(), int(2)]),
                        -pow(p.args()[0].clone(), int(2)),
                    ],
                ));
            }
        }
        let mut letters: Vec<Expr> = parts.into_iter().collect();
        letters.sort_by_key(|e| {
            let simple = matches!(e, Sym(_));
            let sine = if cos_first { e.is("Sin") } else { e.is("Cos") };
            (simple, sine, std::cmp::Reverse(e.size()))
        });
        desk.letters = letters;
        let mut out = vec![];
        for r in rules.iter().chain(&used) {
            if let Some(f) = desk.read_basic(r)
                && !f.top.is_zero()
            {
                out.push(f.top);
            }
        }
        desk.rules = poly::complete(&out);
        desk
    }

    // The parts of an angle, added one at a time. Each part doubles the work, and again for a sine inside
    // a sine, so a long angle stays whole
    fn turns(&self, e: &Expr) -> Vec<(RBig, Expr)> {
        let e = expand(e);
        let whole = scaled(&e);
        let most = if e.has_head(&["Sin", "Cos"]) { 5 } else { 8 };
        if e.terms().len() > most || self.facts.lone.contains(&whole.1) {
            return vec![whole];
        }
        e.terms().iter().map(|t| t.split_number()).collect()
    }

    fn collect(&mut self, e: &Expr, parts: &mut BTreeSet<Expr>) {
        let (head, args) = match e {
            Num(_) => return,
            Sym(_) | Expr::Str(_) => {
                parts.insert(e.clone());
                return;
            }
            Call(head, args) => (&**head, args),
        };
        match head {
            "Plus" | "Times" => args.iter().for_each(|a| self.collect(a, parts)),
            "Power" => {
                if let Some((keep, _, off)) = split_power(&args[0], &args[1], &self.facts) {
                    parts.extend(keep);
                    return self.collect(&off, parts);
                }
                if is_high(e) {
                    parts.insert(upright(e));
                    return self.collect(&args[0], parts);
                }
                if args[1].whole().is_some() {
                    return self.collect(&args[0], parts);
                }
                for t in expand(&args[1]).terms() {
                    let (n, m) = t.split_number();
                    if m.is_one() && n.is_int() {
                        let whole = raw("Power", vec![args[0].clone(), Num(n)]);
                        self.collect(&whole, parts);
                        continue;
                    }
                    // Only the size of the step matters for a plain root
                    let root = RBig::from_parts(1.into(), n.denominator().clone());
                    let step = if m.is_one() && within(&n, &root, MOST) {
                        root
                    } else {
                        n.clone()
                    };
                    self.unit(&args[0], m, step, n, MOST);
                    if !matches!(args[0], Num(_)) {
                        self.collect(&args[0], parts);
                    }
                }
            }
            "Sin" | "Cos" if args.len() == 1 => {
                for (n, m) in self.turns(&args[0]) {
                    self.unit(&angle(), m, n.clone(), n, 40);
                }
            }
            _ => {
                // The square of Abs[u] is u^2, so u needs its letters too
                if head == "Abs" {
                    self.collect(&args[0], parts);
                }
                parts.insert(e.clone());
            }
        }
    }

    // E^(t/2) and E^(t/3) are both powers of E^(t/6). Steps that would need huge powers stay apart
    fn unit(&mut self, base: &Expr, m: Expr, step: RBig, n: RBig, most: i64) {
        use dashu::base::Abs;
        let (step, n) = (step.abs(), n.abs());
        let slot = self.units.entry((base.clone(), m)).or_default();
        for (old, top) in slot.iter_mut() {
            let g = gcd(old, &step);
            let high = if *top > n { top.clone() } else { n.clone() };
            if within(&high, &g, most) {
                *old = g;
                *top = high;
                return;
            }
        }
        slot.push((step, n));
    }

    // The step that n is a multiple of, and how many of them it takes
    fn steps(&self, base: Expr, m: &Expr, n: &RBig, most: i64) -> Option<(RBig, i64)> {
        for (unit, _) in self.units.get(&(base, m.clone()))? {
            if let Some(k) = super::expr::small(&(n / unit)).filter(|k| k.abs() <= most) {
                return Some((unit.clone(), k));
            }
        }
        None
    }

    fn index(&self, e: &Expr) -> Option<usize> {
        self.letters.iter().position(|l| l == e)
    }

    fn letter(&self, e: &Expr, k: i64) -> Option<Frac> {
        let p = Poly::letter(self.index(e)?).pow(k.unsigned_abs().try_into().ok()?);
        Some(if k < 0 {
            Frac {
                top: Poly::one(),
                bottom: p,
            }
        } else {
            Frac {
                top: p,
                bottom: Poly::one(),
            }
        })
    }

    // None if a part has no value, such as a division by zero
    pub fn read(&self, e: &Expr) -> Option<Frac> {
        self.read_basic(&basics(e, &self.facts))
    }

    fn read_basic(&self, e: &Expr) -> Option<Frac> {
        let one = Frac {
            top: Poly::one(),
            bottom: Poly::one(),
        };
        let (head, args) = match e {
            Num(n) => {
                return Some(Frac {
                    top: Poly::num(n.clone()),
                    ..one
                });
            }
            Sym(_) | Expr::Str(_) => return self.letter(e, 1),
            Call(head, args) => (&**head, args),
        };
        match head {
            "Plus" => {
                let mut out = Frac {
                    top: Poly::default(),
                    bottom: Poly::one(),
                };
                for a in args {
                    out = self.plus(&out, &self.read_basic(a)?);
                }
                self.tidy(out)
            }
            "Times" => {
                let mut out = one;
                for a in args {
                    out = self.times(&out, &self.read_basic(a)?);
                }
                self.tidy(out)
            }
            "Power" => {
                if let Some((keep, side, off)) = split_power(&args[0], &args[1], &self.facts) {
                    let mut out = self.read_basic(&off)?;
                    for p in &keep {
                        out = self.times(&out, &self.letter(p, side)?);
                    }
                    return self.tidy(out);
                }
                if is_high(e) {
                    let side = if args[1].num().is_some_and(negative) {
                        -1
                    } else {
                        1
                    };
                    return self.letter(&upright(e), side);
                }
                if let Some(k) = args[1].whole() {
                    let f = self.read_basic(&args[0])?;
                    let n: u32 = k.unsigned_abs().try_into().ok()?;
                    let (top, bottom) = (f.top.pow(n), f.bottom.pow(n));
                    return self.tidy(if k < 0 {
                        Frac {
                            top: bottom,
                            bottom: top,
                        }
                    } else {
                        Frac { top, bottom }
                    });
                }
                let mut out = one;
                for t in expand(&args[1]).terms() {
                    let (n, m) = t.split_number();
                    if m.is_one() && n.is_int() {
                        let k = Num(n);
                        out = self.times(
                            &out,
                            &self.read_basic(&raw("Power", vec![args[0].clone(), k]))?,
                        );
                        continue;
                    }
                    let (unit, k) = self.steps(args[0].clone(), &m, &n, MOST)?;
                    let letter = raw("Power", vec![args[0].clone(), Num(unit) * m]);
                    out = self.times(&out, &self.letter(&letter, k)?);
                }
                self.tidy(out)
            }
            "Sin" | "Cos" if args.len() == 1 => {
                // Add the angles one at a time
                let (mut c, mut s) = (Poly::one(), Poly::default());
                for (n, m) in self.turns(&args[0]) {
                    let (unit, k) = self.steps(angle(), &m, &n, 40)?;
                    let step = turn(unit, &m);
                    let sin = Poly::letter(self.index(&raw("Sin", vec![step.clone()]))?);
                    let cos = Poly::letter(self.index(&raw("Cos", vec![step]))?);
                    let sin = if k < 0 { sin.scale(&(-1).into()) } else { sin };
                    for _ in 0..k.abs() {
                        let next = c.mul(&cos).sub(&s.mul(&sin));
                        s = self.reduce(&s.mul(&cos).add(&c.mul(&sin)));
                        c = self.reduce(&next);
                    }
                }
                Some(Frac {
                    top: if head == "Sin" { s } else { c },
                    bottom: Poly::one(),
                })
            }
            _ => self.letter(e, 1),
        }
    }

    pub fn reduce(&self, p: &Poly) -> Poly {
        if self.rules.is_empty() {
            p.clone()
        } else {
            poly::reduce(p, &self.rules)
        }
    }

    pub fn plus(&self, a: &Frac, b: &Frac) -> Frac {
        if a.bottom == b.bottom {
            return Frac {
                top: a.top.add(&b.top),
                bottom: a.bottom.clone(),
            };
        }
        let g = poly::gcd(&a.bottom, &b.bottom);
        let left = a.bottom.divide(&g).unwrap();
        let right = b.bottom.divide(&g).unwrap();
        Frac {
            top: a.top.mul(&right).add(&b.top.mul(&left)),
            bottom: a.bottom.mul(&right),
        }
    }

    pub fn times(&self, a: &Frac, b: &Frac) -> Frac {
        Frac {
            top: a.top.mul(&b.top),
            bottom: a.bottom.mul(&b.bottom),
        }
    }

    pub fn tidy(&self, f: Frac) -> Option<Frac> {
        let top = self.reduce(&f.top);
        let bottom = self.reduce(&f.bottom);
        if bottom.is_zero() {
            return None;
        }
        if top.is_zero() {
            return Some(Frac {
                top,
                bottom: Poly::one(),
            });
        }
        let g = poly::gcd(&top, &bottom);
        let (top, bottom) = (top.divide(&g)?, bottom.divide(&g)?);
        let n = bottom.number_part();
        Some(Frac {
            top: top.scale(&(RBig::ONE / &n)),
            bottom: bottom.scale(&(RBig::ONE / n)),
        })
    }

    // The same formula with every bottom that is always 0 written as 0
    fn with_zeros(&self, e: &Expr) -> Expr {
        let Call(head, args) = e else {
            return e.clone();
        };
        let args: Vec<Expr> = args.iter().map(|a| self.with_zeros(a)).collect();
        if &**head == "Power"
            && args[1].leading_minus()
            && self.read(&args[0]).is_some_and(|f| f.top.is_zero())
        {
            return pow(int(0), args[1].clone());
        }
        call(head, args)
    }

    pub fn write(&self, p: &Poly) -> Expr {
        let mut out = vec![];
        for (key, n) in &p.0 {
            let mut parts = vec![Num(n.clone())];
            for (i, k) in key.iter().enumerate() {
                if *k > 0 {
                    parts.push(pow(self.letters[i].clone(), int(*k as i64)));
                }
            }
            out.push(mul(parts));
        }
        add(out)
    }

    fn write_factors(&self, p: &Poly) -> Expr {
        let (n, parts) = p.factor();
        let mut out = vec![Num(n)];
        for (f, k) in parts {
            out.push(pow(self.write(&f), int(k as i64)));
        }
        mul(out)
    }

    pub fn write_frac(&self, f: &Frac, factors: bool) -> Expr {
        if factors {
            self.write_factors(&f.top) / self.write_factors(&f.bottom)
        } else {
            self.write(&f.top) / self.write(&f.bottom)
        }
    }

    pub fn position(&self, x: &Expr) -> Option<usize> {
        self.index(x)
    }

    pub fn letter_list(&self) -> &[Expr] {
        &self.letters
    }
}

// Rewrite in terms of a few basic functions, and use the facts to drop Abs, Max and Min
fn basics(e: &Expr, facts: &Facts) -> Expr {
    let Call(head, args) = e else {
        return e.clone();
    };
    // ArcSin[Sin[x]] is x only while x stays inside the range the inverse can give
    if let ("ArcSin", "Sin") | ("ArcCos", "Cos") | ("ArcTan", "Tan") =
        (&**head, args.first().map_or("", |a| a.head()))
    {
        let turn = basics(&args[0].args()[0], facts);
        let half = sym("Pi") / int(2);
        let (lo, hi) = if &**head == "ArcCos" {
            (int(0), sym("Pi"))
        } else {
            (-&half, half)
        };
        let least = i8::from(&**head == "ArcTan");
        if facts.sign(&(&turn - lo)).0 >= least && facts.sign(&(hi - &turn)).0 >= least {
            return turn;
        }
    }
    let args: Vec<Expr> = args.iter().map(|a| basics(a, facts)).collect();
    let e = call(head, args);
    let Call(head, args) = &e else {
        return e;
    };
    let one = |a: &Expr| tidy(a, facts);
    match &**head {
        "Tan" => {
            let a = one(&args[0]);
            basics(
                &(call("Sin", vec![a.clone()]) / call("Cos", vec![a])),
                facts,
            )
        }
        "Sinh" | "Cosh" | "Tanh" => {
            let a = one(&args[0]);
            let (up, down) = (super::expr::exp(a.clone()), super::expr::exp(-a));
            match &**head {
                "Sinh" => (up - down) / int(2),
                "Cosh" => (up + down) / int(2),
                _ => (&up - &down) / (up + down),
            }
        }
        "Sin" | "Cos" if args.len() == 1 => {
            // Take whole twelfths of a turn out of the angle
            let a = expand(&one(&args[0]));
            let (mut turn, mut rest) = (vec![], vec![]);
            for t in a.terms() {
                let (n, m) = t.split_number();
                // Cos[2 ArcCos[x]] is 2 x^2 - 1
                if matches!(m.head(), "ArcSin" | "ArcCos" | "ArcTan")
                    && let Some(k) = small(&n).filter(|k| k.abs() <= 12)
                {
                    let f = |h: &str, x: &Expr| basics(&call(h, vec![x.clone()]), facts);
                    let (s, c) = (f("Sin", &m), f("Cos", &m));
                    let (mut sin, mut cos) = (int(0), int(1));
                    for _ in 0..k.abs() {
                        (sin, cos) = (
                            expand(&(&sin * &c + &cos * &s)),
                            expand(&(&cos * &c - &sin * &s)),
                        );
                    }
                    if k < 0 {
                        sin = -sin;
                    }
                    let left = &a - &t;
                    return if &**head == "Sin" {
                        f("Sin", &left) * cos + f("Cos", &left) * sin
                    } else {
                        f("Cos", &left) * cos - f("Sin", &left) * sin
                    };
                }
                if m.is_sym("Pi") && (&n * RBig::from(12)).is_int() {
                    turn.push(t);
                } else {
                    rest.push(t);
                }
            }
            let (turn, rest) = (add(turn), add(rest));
            if turn.is_zero() || rest.is_zero() {
                return call(head, vec![a]);
            }
            let f = |h: &str, x: &Expr| call(h, vec![x.clone()]);
            if &**head == "Sin" {
                f("Sin", &rest) * f("Cos", &turn) + f("Cos", &rest) * f("Sin", &turn)
            } else {
                f("Cos", &rest) * f("Cos", &turn) - f("Sin", &rest) * f("Sin", &turn)
            }
        }
        "Abs" => {
            let a = one(&args[0]);
            match facts.sign(&a) {
                (0.., _) => a,
                (_, ..=0) => -a,
                _ => call("Abs", vec![a]),
            }
        }
        "Sign" => match facts.sign(&args[0]) {
            (1, _) => int(1),
            (_, -1) => int(-1),
            _ => call("Sign", vec![one(&args[0])]),
        },
        "Max" | "Min" => {
            let mut keep: Vec<Expr> = args.iter().map(one).collect();
            let mut i = 0;
            while i < keep.len() {
                let covered = (0..keep.len()).any(|j| {
                    let gap = if &**head == "Max" {
                        &keep[j] - &keep[i]
                    } else {
                        &keep[i] - &keep[j]
                    };
                    i != j && facts.is_nonneg(&gap)
                });
                if covered {
                    keep.remove(i);
                } else {
                    i += 1;
                }
            }
            call(head, keep)
        }
        "Log" if args.len() == 1 => split_log(&args[0], facts),
        // A fixed zero base gives 0 everywhere the power has a value.
        "Power" if args[0].is_zero() && args[1].num().is_none() => int(0),
        "Power"
            if args[1].whole().is_none() && split_power(&args[0], &args[1], facts).is_none() =>
        {
            split_root(&args[0], &args[1], facts)
        }
        "Plus" | "Times" | "Power" => e,
        _ => call(
            head,
            args.iter()
                .map(|a| if a.is("List") { a.clone() } else { one(a) })
                .collect(),
        ),
    }
}

// Log[a b] is Log[a] + Log[b] when both are known to be positive
fn split_log(x: &Expr, facts: &Facts) -> Expr {
    let desk = Desk::new(&[x], facts);
    let Some(f) = desk.read(x) else {
        return sym("Indeterminate");
    };
    let mut out = vec![];
    let mut keep = vec![];
    for (p, flip) in [(&f.top, 1i64), (&f.bottom, -1)] {
        let (n, parts) = p.factor();
        if n < RBig::ZERO {
            keep.push(int(-1));
        }
        use dashu::base::Abs;
        out.push(int(flip) * call("Log", vec![Num(n.abs())]));
        for (q, k) in parts {
            let part = desk.write(&q);
            let k = k as i64 * flip;
            if facts.is_positive(&part) {
                out.push(int(k) * call("Log", vec![part]));
            } else if k % 2 == 0 {
                out.push(int(k) * call("Log", vec![call("Abs", vec![part])]));
            } else {
                // A pair of negative parts is fine too, so these stay together
                keep.push(pow(part, int(k)));
            }
        }
    }
    let inside = mul(keep);
    if !inside.is_one() {
        out.push(call("Log", vec![inside]));
    }
    add(out)
}

// Pull squares and known positive parts out of a root
fn split_root(base: &Expr, e: &Expr, facts: &Facts) -> Expr {
    if matches!(base, Num(_)) || base.is_sym("E") {
        let e = expand(&tidy(e, facts));
        return mul(e
            .terms()
            .into_iter()
            .map(|t| pow(base.clone(), t))
            .collect());
    }
    let e = &expand(&tidy(e, facts));
    let desk = Desk::new(&[base], facts);
    let Some(f) = desk.read(base) else {
        return sym("Indeterminate");
    };
    if f.top.is_zero() {
        return int(0);
    }
    let mut out = vec![];
    let mut inside = Poly::one();
    for (p, flip) in [(&f.top, 1i64), (&f.bottom, -1)] {
        let (n, parts) = p.factor();
        use dashu::base::Abs;
        out.push(pow(Num(n.clone().abs()), int(flip) * e));
        if n < RBig::ZERO {
            inside = inside.scale(&(-1).into());
        }
        for (q, k) in parts {
            let part = desk.write(&q);
            let k = k as i64 * flip;
            if facts.is_positive(&part) || facts.is_nonneg(&part) && k > 0 {
                out.push(open_power(&part, &(int(k) * e), facts));
                continue;
            }
            let size = match facts.sign(&part) {
                (0.., _) => part,
                (_, ..=0) => -part,
                _ => call("Abs", vec![part]),
            };
            // 1/p is p/p^2, so an odd part always ends up on top
            let even = if k % 2 == 0 { k } else { k - 1 };
            if even != 0 {
                out.push(open_power(&size, &(int(even) * e), facts));
            }
            if k % 2 != 0 {
                inside = inside.mul(&q);
            }
        }
    }
    let inside = desk.write(&inside);
    if !inside.is_one() {
        out.push(open_power(&inside, e, facts));
    }
    mul(out)
}

// A base such as x^(1/3) only has a value from 0 up, so its power joins the outer one
fn open_power(base: &Expr, e: &Expr, facts: &Facts) -> Expr {
    let (base, e) = if base.is("Power")
        && (base.can_join_power(e) || facts.is_nonneg(&base.args()[0]) || is_whole(e, facts))
    {
        let (inner, k) = base.base_power();
        (inner, expand(&(k * e)))
    } else {
        (base.clone(), e.clone())
    };
    mul(e
        .terms()
        .into_iter()
        .map(|t| pow(base.clone(), t))
        .collect())
}

// One form for equal formulas, as far as the rules reach
pub fn tidy(e: &Expr, facts: &Facts) -> Expr {
    if matches!(e, Num(_) | Sym(_) | Expr::Str(_)) {
        return e.clone();
    }
    if e.is("List") {
        return raw("List", e.args().iter().map(|a| tidy(a, facts)).collect());
    }
    let desk = Desk::new(&[e], facts);
    match desk.read(e) {
        Some(f) => desk.write_frac(&f, false),
        None => sym("Indeterminate"),
    }
}

pub fn simplify(e: &Expr, facts: &Facts) -> Expr {
    match e {
        Num(_) | Sym(_) | Expr::Str(_) => return e.clone(),
        Call(head, args) => {
            let deep = [
                "List",
                "Rule",
                "Less",
                "LessEqual",
                "And",
                "Or",
                "Derivative",
            ];
            if deep.contains(&&**head) {
                return call(head, args.iter().map(|a| simplify(a, facts)).collect());
            }
            if &**head == "Piecewise" {
                return e.clone();
            }
        }
    }
    let mut best = e.clone();
    let facts = &with_lone(e, facts);
    for cos_first in [false, true] {
        if cos_first && !e.has_head(&["Sin", "Cos", "Tan"]) {
            break;
        }
        let desk = Desk::build(&[e], facts, cos_first);
        let Some(f) = desk.read(e) else {
            let plain = desk.with_zeros(e);
            if plain.undefined() {
                return plain;
            }
            continue;
        };
        keep_shorter(&mut best, desk.write_frac(&f, false));
        keep_shorter(&mut best, desk.write_frac(&f, true));
        // Sharing the bottom among the terms sometimes cancels more
        let bottom = desk.write(&f.bottom);
        let shared = desk.write(&f.top).terms().into_iter().map(|t| t / &bottom);
        keep_shorter(&mut best, add(shared.collect()));
    }
    if best.is("Plus") {
        // Terms that share a factor, such as E^(-w t), go together
        let together = gather(&best);
        keep_shorter(&mut best, together);
    }
    best
}

fn keep_shorter(best: &mut Expr, new: Expr) {
    if !new.undefined() && weight(&new) < weight(best) {
        *best = new;
    }
}

fn gather(e: &Expr) -> Expr {
    let mut groups: BTreeMap<Expr, Vec<Expr>> = BTreeMap::new();
    for t in e.terms() {
        let (mut key, mut rest) = (vec![], vec![]);
        for f in t.factors() {
            let special = f.is("Power") && !matches!(f.args()[1], Num(_))
                || matches!(&f, Call(h, _) if &**h != "Power");
            if special { &mut key } else { &mut rest }.push(f);
        }
        groups.entry(mul(key)).or_default().push(mul(rest));
    }
    add(groups
        .into_iter()
        .map(|(k, v)| {
            let sum = add(v);
            if sum.is("Plus") && !k.is_one() {
                raw("Times", {
                    let mut a = k.factors();
                    a.push(sum);
                    a.sort();
                    a
                })
            } else {
                k * sum
            }
        })
        .collect())
}

// Shorter is simpler. The sine of an arctangent counts extra, since 2 t/(1 + t^2) beats Sin[2 ArcTan[t]] in code
pub fn weight(e: &Expr) -> usize {
    fn round_trips(e: &Expr) -> usize {
        let here = matches!(e.head(), "Sin" | "Cos" | "Tan")
            && e.has_head(&["ArcSin", "ArcCos", "ArcTan"]);
        usize::from(here) + e.args().iter().map(round_trips).sum::<usize>()
    }
    e.to_string().len() + e.size() + 20 * round_trips(e)
}

pub enum Verdict {
    Proven,
    // They differ here
    False(Point),
    // Equal at every point tried, to this many digits
    Likely(usize),
    Unsure,
}

// Is e exactly 0 wherever the facts hold?
pub fn is_zero_expr(e: &Expr, facts: &Facts) -> Verdict {
    if e.is_zero() {
        return Verdict::Proven;
    }
    if zero_by_rules(e, facts, 0) {
        return Verdict::Proven;
    }
    let letters = e.letters();
    let mut good = 0;
    for seed in 1..=6 {
        let Some(at) = facts.fine_sample(&letters, seed) else {
            break;
        };
        match settled(e, &at, 20) {
            Some(v) if is_zero(&v) => good += 1,
            Some(_) => return Verdict::False(at),
            None => {}
        }
        if letters.is_empty() {
            break;
        }
    }
    if good == 0 {
        return Verdict::Unsure;
    }
    if always_zero(e, facts) {
        return Verdict::Proven;
    }
    if too_many(e, facts) {
        return Verdict::Unsure;
    }
    match first_miss(e, &int(0), facts) {
        Some(Miss::Apart(at)) => Verdict::False(at),
        _ => Verdict::Likely(900),
    }
}

// Are these two always equal? A look at one point rules most out
pub fn same(a: &Expr, b: &Expr, facts: &Facts) -> bool {
    let gap = a - b;
    if let Some(at) = facts.sample(&gap.letters(), 1)
        && let Some(v) = Real::new(200).value(&gap, &at)
        && size(&v) > -100
    {
        return false;
    }
    zero_by_rules(&gap, facts, 0)
}

pub fn zero_by_rules(e: &Expr, facts: &Facts, depth: usize) -> bool {
    let desk = Desk::new(&[e], &with_lone(e, facts));
    if desk.read(e).is_some_and(|f| f.top.is_zero()) {
        return true;
    }
    if depth > 5 {
        return false;
    }
    // A corner such as Abs[u] or Max[u, v] splits into the case on each side
    let Some((u, v)) = corner(e) else {
        return false;
    };
    let gap = &u - &v;
    for side in [
        raw("LessEqual", vec![int(0), gap.clone()]),
        raw("LessEqual", vec![gap.clone(), int(0)]),
    ] {
        let up = side.args()[0].is_zero();
        let part = e.swap_with(&mut |x| {
            if x.is("Abs") && x.args()[0] == u && v.is_zero() {
                return Some(if up { u.clone() } else { -&u });
            }
            if (x.is("Max") || x.is("Min")) && x.args()[0] == u && x.args()[1] == v {
                let first = up == x.is("Max");
                let mut rest = x.args()[2..].to_vec();
                rest.push(if first { u.clone() } else { v.clone() });
                return Some(call(x.head(), rest));
            }
            None
        });
        if !zero_by_rules(&part, &facts.with(&side), depth + 1) {
            return false;
        }
    }
    true
}

fn corner(e: &Expr) -> Option<(Expr, Expr)> {
    for a in e.args() {
        if let Some(found) = corner(a) {
            return Some(found);
        }
    }
    if e.is("Abs") {
        return Some((e.args()[0].clone(), int(0)));
    }
    if e.is("Max") || e.is("Min") {
        return Some((e.args()[0].clone(), e.args()[1].clone()));
    }
    None
}

pub fn show_point(at: &Point) -> String {
    let mut out = vec![];
    for (k, v) in at {
        let text = fraction_near(v).unwrap_or_else(|| short(plain(v)));
        out.push(format!("{k} = {text}"));
    }
    out.join(", ")
}

// A place that was rounded, such as 10/3, by its real name
fn fraction_near(v: &Big) -> Option<String> {
    let given = v.precision();
    if v.digits() + 64 <= given {
        return None;
    }
    let v = RBig::try_from(v.clone()).ok()?;
    let off = v.clone().abs() / RBig::from(UBig::ONE << (given - 8));
    let near = RBig::simplest_in(&v - &off, v + off);
    (*near.denominator() < 10_000u16.into()).then(|| near.to_string())
}

pub fn short(x: f64) -> String {
    if x == 0.0 {
        return "0".into();
    }
    let text = format!("{x:.6}");
    if x.abs() < 1e-4 || x.abs() > 1e9 {
        format!("{x:.5e}")
    } else {
        text.trim_end_matches('0').trim_end_matches('.').to_string()
    }
}
