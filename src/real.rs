use super::expr::{Call, Expr, Name, Num, Sym, small};
use dashu::{
    base::{Abs, BitTest, PowerOfTwo, Sign},
    float::{ConstCache, Context, FBig, round::mode::HalfEven},
    integer::IBig,
    rational::RBig,
};
use std::collections::BTreeMap;

pub type Big = FBig<HalfEven, 2>;
pub type Point = BTreeMap<Name, Big>;

// The slack of a number that was never rounded, and the size of 0
const EXACT: isize = isize::MIN / 4;
// E^-(10^13) is too small to write out. It and anything smaller stay below 2 to this power
const SPECK: isize = -(1 << 39);

// Works out formulas with as many digits as asked for. None means the value does not exist.
pub struct Real {
    pub bits: usize,
    // Size of the largest or smallest number met on the way, as a power of two.
    // Next to a number that size, a gap can be too small for these bits to show
    pub reach: usize,
    // The last value rests on a sum that cancelled, so its size means nothing
    noisy: bool,
    // A number was too large to write out. That is not the same as having no value
    pub huge: bool,
    // A number was longer than the digits kept, so what Mod or Floor made of it means nothing
    pub blurred: bool,
    // A step came out right at its edge as far as these bits can show, such as Floor[x/3] at 6
    pub close: bool,
    // The last value is off by less than this power of two
    pub slack: isize,
    ctx: Context<HalfEven>,
    cache: ConstCache,
    known: BTreeMap<String, Big>,
}

pub fn is_neg(x: &Big) -> bool {
    x.sign() == Sign::Negative && !is_zero(x)
}

pub fn is_zero(x: &Big) -> bool {
    x.repr().significand().is_zero()
}

// Power of two just above the size of x
pub fn size(x: &Big) -> isize {
    if is_zero(x) {
        return EXACT;
    }
    x.repr().exponent() + x.digits() as isize
}

pub fn plain(x: &Big) -> f64 {
    x.to_f64().value()
}

// The slack of two errors together
fn both(a: isize, b: isize) -> isize {
    if a.max(b) <= EXACT {
        EXACT
    } else {
        a.max(b) + 1
    }
}

// The slack after multiplying by a number of this size
fn grown(slack: isize, by: isize) -> isize {
    if slack <= EXACT {
        EXACT
    } else {
        slack.saturating_add(by).max(EXACT)
    }
}

// The slack of a square root of about 0
fn half_way(slack: isize) -> isize {
    if slack <= EXACT { EXACT } else { slack / 2 + 1 }
}

// Is E^x too large or too small to write out?
fn far_out(x: &Big) -> bool {
    size(x) > 40
}

impl Real {
    pub fn new(bits: usize) -> Real {
        Real {
            bits,
            reach: 0,
            noisy: false,
            huge: false,
            blurred: false,
            close: false,
            slack: EXACT,
            ctx: Context::new(bits),
            cache: ConstCache::new(),
            known: BTreeMap::new(),
        }
    }

    pub fn int(&self, n: i64) -> Big {
        Big::from(IBig::from(n)).with_precision(self.bits).value()
    }

    pub fn num(&self, n: &RBig) -> Big {
        let top = Big::from(n.numerator().clone())
            .with_precision(self.bits)
            .value();
        if n.is_int() {
            return top;
        }
        top / Big::from(IBig::from(n.denominator().clone()))
            .with_precision(self.bits)
            .value()
    }

    pub fn float(&self, x: f64) -> Big {
        Big::try_from(x).unwrap().with_precision(self.bits).value()
    }

    pub fn pi(&mut self) -> Big {
        self.ctx.pi::<2>(Some(&mut self.cache)).value()
    }

    fn note(&mut self, size: usize) {
        if !self.noisy {
            self.reach = self.reach.max(size);
        }
    }

    pub fn exp(&mut self, x: &Big) -> Option<Big> {
        if far_out(x) {
            self.note(1 << 40);
            self.huge |= !is_neg(x);
            // Far too small to write out, yet still above 0
            return is_neg(x).then(|| {
                Big::from_parts(IBig::ONE, 4 * SPECK)
                    .with_precision(self.bits)
                    .value()
            });
        }
        let out = self.ctx.exp(x.repr(), Some(&mut self.cache)).ok()?.value();
        self.note(size(&out).unsigned_abs());
        Some(out)
    }

    pub fn ln(&mut self, x: &Big) -> Option<Big> {
        if is_neg(x) || is_zero(x) {
            return None;
        }
        Some(self.ctx.ln(x.repr(), Some(&mut self.cache)).ok()?.value())
    }

    pub fn sqrt(&self, x: &Big) -> Option<Big> {
        (!is_neg(x)).then(|| if is_zero(x) { x.clone() } else { x.sqrt() })
    }

    pub fn sin_cos(&mut self, x: &Big) -> Option<(Big, Big)> {
        if size(x) > 4000 {
            return None;
        }
        let (s, c) = self.ctx.sin_cos(x.repr(), Some(&mut self.cache));
        Some((s.ok()?.value(), c.ok()?.value()))
    }

    pub fn atan(&mut self, x: &Big) -> Option<Big> {
        Some(self.ctx.atan(x.repr(), Some(&mut self.cache)).ok()?.value())
    }

    pub fn whole_power(&self, base: &Big, k: i64) -> Option<Big> {
        if is_zero(base) {
            return (k > 0).then(|| self.int(0));
        }
        if size(base)
            .unsigned_abs()
            .saturating_mul(k.unsigned_abs() as usize)
            > 1 << 40
        {
            return None;
        }
        let mut out = self.int(1);
        let mut square = base.clone();
        let mut left = k.unsigned_abs();
        while left > 0 {
            if left & 1 == 1 {
                out *= &square;
            }
            left >>= 1;
            if left > 0 {
                square = &square * &square;
            }
        }
        if k < 0 {
            Some(self.int(1) / out)
        } else {
            Some(out)
        }
    }

    pub fn value(&mut self, e: &Expr, at: &Point) -> Option<Big> {
        let close = std::mem::take(&mut self.close);
        let blurred = std::mem::take(&mut self.blurred);
        let out = self.estimate(e, at);
        // Across a jump, the other branch can have any size. A caller at
        // fixed precision cannot use the error within just one branch.
        if self.close || self.blurred {
            self.slack = isize::MAX;
        }
        self.close |= close;
        self.blurred |= blurred;
        out
    }

    // Within a branch. The adaptive evaluator retries uncertain choices with more bits.
    fn estimate(&mut self, e: &Expr, at: &Point) -> Option<Big> {
        let before = std::mem::take(&mut self.noisy);
        self.slack = EXACT;
        let out = match e {
            Num(n) => {
                let out = self.num(n);
                let short =
                    n.denominator().is_power_of_two() && n.numerator().bit_len() <= self.bits;
                if !short {
                    self.slack = self.step(&out);
                }
                out
            }
            Sym(s) => match at.get(s) {
                Some(x) => {
                    let given = match x.precision() {
                        0 => self.bits,
                        p => p.min(self.bits),
                    };
                    // A number with digits to spare was not rounded
                    if x.digits() + 64 > given {
                        self.slack = size(x) - given as isize;
                    }
                    // Sqrt[a] would only be as good as the digits given for a
                    if x.precision() < self.bits {
                        x.clone().with_precision(self.bits).value()
                    } else {
                        x.clone()
                    }
                }
                None => {
                    let out = self.constant(s)?;
                    self.slack = self.step(&out) + 16;
                    out
                }
            },
            Call(head, args) => self.call(head, args, at)?,
            _ => return None,
        };
        if !is_zero(&out) {
            self.note(size(&out).unsigned_abs());
        }
        self.noisy |= before;
        Some(out)
    }

    // What rounding one result does to it
    fn step(&self, out: &Big) -> isize {
        size(out) - self.bits as isize
    }

    // Is it 0, as far as these bits can show?
    fn gone(&mut self, x: &Big, slack: isize) -> bool {
        let gone = size(x) <= slack;
        self.close |= gone && slack > EXACT;
        gone
    }

    // Did most of the digits cancel?
    fn cancels(&self, out: &Big, from: isize) -> bool {
        size(out) < from - (self.bits as isize) * 3 / 5
    }

    // Too long to have digits left after the point
    fn outgrown(&self, x: &Big) -> bool {
        size(x) + 30 > self.bits as isize
    }

    fn constant(&mut self, name: &str) -> Option<Big> {
        if name == "Pi" {
            return Some(self.pi());
        }
        if let Some(x) = self.known.get(name) {
            return Some(x.clone());
        }
        let x = match name {
            "E" => self.exp(&self.int(1))?,
            "Catalan" => {
                // 3/8 of a fast sum plus Pi/8 Log[2 + Sqrt[3]]
                let mut term = self.int(1);
                let mut sum = self.int(1);
                for k in 1..self.bits as i64 {
                    term = term * self.int(k * k) / self.int(2 * k * (2 * k - 1));
                    let odd = 2 * k + 1;
                    sum += &term / self.int(odd * odd);
                    if size(&term) < -(self.bits as isize) - 8 {
                        break;
                    }
                }
                let log = self.ln(&(self.int(2) + self.int(3).sqrt()))?;
                (sum * self.int(3) + self.pi() * log) / self.int(8)
            }
            "EulerGamma" => {
                let n = self.bits as i64 / 5 + 4;
                let log = self.ln(&self.int(n))?;
                let (mut term, mut h) = (self.int(1), self.int(0));
                let (mut top, mut bottom) = (-log.clone(), self.int(1));
                for k in 1..8 * n {
                    term = term * self.int(n * n) / self.int(k * k);
                    h += self.int(1) / self.int(k);
                    top += &term * (&h - &log);
                    bottom += &term;
                    if size(&term) < -(self.bits as isize) {
                        break;
                    }
                }
                top / bottom
            }
            _ => return None,
        };
        self.known.insert(name.into(), x.clone());
        Some(x)
    }

    // base^k for a whole k
    fn raised(&mut self, base: &Big, slack: isize, k: i64) -> Option<Big> {
        if k < 1 && self.gone(base, slack) {
            return None;
        }
        let Some(out) = self.whole_power(base, k) else {
            let out = self.power(&base.clone().abs(), slack, &self.int(k), EXACT)?;
            return Some(if is_neg(base) && k % 2 != 0 {
                -out
            } else {
                out
            });
        };
        let times = k.unsigned_abs().max(1).ilog2() as isize + 1;
        let by = if size(base) > slack {
            size(&out) - size(base)
        } else {
            slack.saturating_mul(k as isize - 1)
        };
        self.slack = grown(slack, by + times);
        if k < 1 || (base.digits() as i64).saturating_mul(k) > self.bits as i64 {
            self.slack = both(self.slack, self.step(&out) + times);
        }
        Some(out)
    }

    fn root(&mut self, x: &Big, slack: isize) -> Option<Big> {
        if self.gone(x, slack) {
            self.slack = half_way(slack);
            return Some(self.int(0));
        }
        let out = self.sqrt(x)?;
        self.slack = both(grown(slack, -size(&out)), self.step(&out));
        Some(out)
    }

    fn grow(&mut self, x: &Big, slack: isize) -> Option<Big> {
        let out = self.exp(x)?;
        if far_out(x) {
            // Too much of x cancelled to say which side of 0 it is on
            self.blurred |= slack > size(x) - 2;
            self.slack = SPECK;
            return Some(out);
        }
        let wild = if slack > 0 { 2 << slack.min(40) } else { 1 };
        self.slack = both(grown(slack, size(&out) + wild), self.step(&out));
        Some(out)
    }

    fn power(&mut self, base: &Big, slack: isize, e: &Big, off: isize) -> Option<Big> {
        if self.gone(base, slack) {
            if self.gone(e, off) || is_neg(e) {
                return None;
            }
            if slack > EXACT {
                self.slack = (slack as f64 * plain(e).min(1.0)) as isize + 1;
            }
            return Some(self.int(0));
        }
        let log = self.ln(base)?;
        let from = both(grown(slack, 1 - size(base)), self.step(&log));
        let up = &log * e;
        let far = both(grown(from, size(e)), grown(off, size(&log)));
        self.grow(&up, both(far, self.step(&up)))
    }

    fn call(&mut self, head: &str, args: &[Expr], at: &Point) -> Option<Big> {
        let bits = self.bits as isize;
        match head {
            "Plus" => {
                let mut out = self.int(0);
                let (mut top, mut low, mut slack) = (EXACT, 0, EXACT);
                for a in args {
                    let v = self.estimate(a, at)?;
                    top = top.max(size(&v));
                    low = low.min(v.repr().exponent());
                    slack = slack.max(self.slack);
                    out += v;
                }
                self.noisy |= self.cancels(&out, top);
                let more = 2 * args.len().next_power_of_two().ilog2() as isize;
                // Short numbers add up without rounding
                if top - low + more > bits {
                    slack = slack.max(top - bits);
                }
                self.slack = grown(slack, more);
                return Some(out);
            }
            "Times" => {
                let mut out = self.int(1);
                let (mut digits, mut slack) = (0, EXACT);
                for a in args {
                    let v = self.estimate(a, at)?;
                    digits += v.digits();
                    let far = size(&v).max(self.slack);
                    slack = both(grown(slack, far), grown(self.slack, size(&out).max(slack)));
                    out *= v;
                }
                if digits > self.bits {
                    slack = both(slack, self.step(&out) + args.len().ilog2() as isize);
                }
                self.slack = slack;
                return Some(out);
            }
            "Power" => {
                let base = self.estimate(&args[0], at)?;
                let slack = self.slack;
                if let Num(n) = &args[1] {
                    if let Some(k) = small(n) {
                        return self.raised(&base, slack, k);
                    }
                    if *n == RBig::from_parts(1.into(), 2u8.into()) {
                        return self.root(&base, slack);
                    }
                    if *n == RBig::from_parts((-1).into(), 2u8.into()) {
                        let root = self.root(&base, slack)?;
                        if is_zero(&root) {
                            return None;
                        }
                        let out = self.int(1) / root;
                        self.slack = both(grown(self.slack, 2 * size(&out)), self.step(&out));
                        return Some(out);
                    }
                }
                let e = self.estimate(&args[1], at)?;
                let off = self.slack;
                if args[0].is_sym("E") {
                    return self.grow(&e, off);
                }
                // A negative base is fine when the power turns out whole
                if is_neg(&base) && !self.gone(&base, slack) {
                    let k = plain(&e).round();
                    if k.abs() < 1e6 && self.gone(&(&e - self.float(k)), off) {
                        return self.raised(&base, slack, k as i64);
                    }
                    return None;
                }
                return self.power(&base, slack, &e, off);
            }
            "Piecewise" => {
                for pair in args[0].args() {
                    if self.holds(&pair.args()[1], at)? {
                        return self.estimate(&pair.args()[0], at);
                    }
                }
                if let Some(other) = args.get(1) {
                    return self.estimate(other, at);
                }
                self.slack = EXACT;
                return Some(self.int(0));
            }
            "Root" => {
                let key = format!("{}#{}", args[0], args[1]);
                if !self.known.contains_key(&key) {
                    let v = super::root::value(&args[0], args[1].whole()?, self.bits)?;
                    self.known
                        .insert(key.clone(), v.with_precision(self.bits).value());
                }
                let out = self.known.get(&key).cloned()?;
                self.slack = self.step(&out) + 1;
                return Some(out);
            }
            "If" if args.len() == 3 => {
                let yes = self.holds(&args[0], at)?;
                return self.estimate(&args[if yes { 1 } else { 2 }], at);
            }
            _ => {}
        }
        let (mut v, mut off) = (vec![], vec![]);
        for a in args {
            v.push(self.estimate(a, at)?);
            off.push(self.slack);
        }
        let slack = off.iter().copied().max()?;
        self.slack = slack;
        let one = self.int(1);
        if matches!(head, "Max" | "Min") {
            let mut best = v[0].clone();
            for x in v {
                if (x > best) == (head == "Max") {
                    best = x;
                }
            }
            return Some(best);
        }
        if v.len() == 2 {
            let (a, b) = (&v[0], &v[1]);
            return match head {
                // Wolfram gives x first
                "ArcTan" => {
                    let out = match (self.gone(a, off[0]), self.gone(b, off[1])) {
                        (true, true) => return None,
                        (_, true) if is_neg(a) => self.pi(),
                        (_, true) => self.int(0),
                        (true, _) if is_neg(b) => -self.pi() / self.int(2),
                        (true, _) => self.pi() / self.int(2),
                        _ => {
                            let t = self.atan(&(b / a))?;
                            match (is_neg(a), is_neg(b)) {
                                (false, _) => t,
                                (true, false) => t + self.pi(),
                                (true, true) => t - self.pi(),
                            }
                        }
                    };
                    let far = grown(slack, 1 - size(a).max(size(b)));
                    self.slack = both(far, self.step(&out));
                    Some(out)
                }
                "Mod" => {
                    if self.gone(b, off[1]) {
                        return None;
                    }
                    let k = (a / b).round();
                    self.blurred |= self.outgrown(&k);
                    let mut far = both(off[0], grown(off[1], size(&k)));
                    if b.digits() + k.digits() > self.bits {
                        far = both(far, self.step(a));
                    }
                    let gap = a - b * k.with_precision(self.bits).value();
                    far = both(far, self.step(&gap));
                    if self.gone(&gap, far) {
                        // gone marks the wrap for a retry. Within this branch the
                        // remainder is near zero, so the divisor is not a tolerance.
                        self.slack = far;
                        return Some(self.int(0));
                    }
                    let out = if is_neg(&gap) == is_neg(b) {
                        gap
                    } else {
                        far = both(far, off[1]);
                        gap + b
                    };
                    self.slack = both(far, self.step(&out));
                    Some(out)
                }
                "Binomial" => {
                    let top = self.gamma(&(a + &one))?;
                    let bottom = self.gamma(&(b + &one))? * self.gamma(&(a - b + &one))?;
                    let out = top / bottom;
                    let by = size(&out).max(0) + size(a).max(size(b)).max(0) + 4;
                    self.slack = both(grown(slack, by), self.step(&out) + 4);
                    Some(out)
                }
                _ => None,
            };
        }
        if v.len() != 1 {
            return None;
        }
        let x = &v[0];
        let two = self.int(2);
        if matches!(head, "Sin" | "Cos" | "Tan" | "Floor" | "Ceiling" | "Round") {
            self.blurred |= self.outgrown(x);
        }
        // How far off the result is before it is rounded.
        // A sum with 1 in it on the way costs the digits below that
        let mut far = slack;
        let sum = slack.max(-bits) + 2;
        let out = match head {
            "Sin" | "Cos" => {
                far = slack.min(1);
                let (s, c) = self.sin_cos(x)?;
                if head == "Sin" { s } else { c }
            }
            "Tan" => {
                let (s, c) = self.sin_cos(x)?;
                if self.gone(&c, slack) {
                    return None;
                }
                let out = s / c;
                far = grown(slack, 2 * size(&out).max(0) + 1);
                out
            }
            "ArcTan" => {
                far = grown(slack, (2 - 2 * size(x)).min(0));
                self.atan(x)?
            }
            "ArcSin" | "ArcCos" => {
                let left = &one - x * x;
                let short = slack <= EXACT && 2 * x.digits() <= self.bits;
                let room = if short { EXACT } else { sum };
                let half = self.pi() / &two;
                let angle = if self.gone(&left, room) {
                    far = half_way(room);
                    if is_neg(x) {
                        -half.clone()
                    } else {
                        half.clone()
                    }
                } else if is_neg(&left) {
                    return None;
                } else {
                    let root = left.sqrt();
                    far = sum - size(&root);
                    self.atan(&(x / root))?
                };
                if head == "ArcSin" {
                    angle
                } else {
                    half - angle
                }
            }
            "Sinh" | "Cosh" | "Tanh" => {
                if size(x) < -20 && head != "Cosh" {
                    // The two halves cancel near zero
                    let mut wide = Real::new(self.bits + 2 * size(x).unsigned_abs().min(100_000));
                    let up = wide.exp(&x.clone().with_precision(wide.bits).value())?;
                    let down = wide.int(1) / &up;
                    let top = &up - &down;
                    let out = if head == "Sinh" {
                        top / wide.int(2)
                    } else {
                        top / (up + down)
                    };
                    let out = out.with_precision(self.bits).value();
                    self.slack = both(slack, self.step(&out));
                    return Some(out);
                }
                if head == "Tanh" {
                    // E^(-2 x) never grows too large to write out
                    let low = self.exp(&(x.clone().abs() * -two))?;
                    let out = (&one - &low) / (&one + &low);
                    // It levels off, so far out an error in x no longer shows
                    far = both(grown(slack, size(&low) + 2), 1 - bits);
                    self.slack = both(far, self.step(&out));
                    return Some(if is_neg(x) { -out } else { out });
                }
                let up = self.exp(&x.clone().abs())?;
                let down = &one / &up;
                far = sum + size(&up);
                match head {
                    "Cosh" => (up + down) / two,
                    _ if is_neg(x) => (down - up) / two,
                    _ => (up - down) / two,
                }
            }
            "ArcSinh" => {
                far = both(grown(slack, (1 - size(x)).min(0)), 1 - bits);
                let y = self.ln(&(x.clone().abs() + (x * x + &one).sqrt()))?;
                if is_neg(x) { -y } else { y }
            }
            "ArcCosh" => {
                let gap = x - &one;
                if self.gone(&gap, slack) {
                    far = half_way(slack);
                    self.int(0)
                } else if is_neg(&gap) {
                    return None;
                } else {
                    let root = (x * x - &one).sqrt();
                    far = both(grown(slack, 1 - size(&root)), 2 - bits - size(&root).min(0));
                    self.ln(&(x + root))?
                }
            }
            "ArcTanh" => {
                let gap = &one - x.clone().abs();
                if self.gone(&gap, slack) || is_neg(&gap) {
                    return None;
                }
                far = sum - size(&gap);
                self.ln(&((&one + x) / (&one - x)))? / two
            }
            "Log" => {
                if self.gone(x, slack) {
                    return None;
                }
                far = grown(slack, 1 - size(x));
                self.ln(x)?
            }
            "Abs" => x.clone().abs(),
            "Sign" => {
                if self.gone(x, slack) {
                    self.int(0)
                } else if is_neg(x) {
                    -one
                } else {
                    one
                }
            }
            "HeavisideTheta" | "UnitStep" => {
                let zero = self.gone(x, slack);
                if zero && head == "HeavisideTheta" {
                    return None;
                }
                let up = zero || !is_neg(x);
                self.int(i64::from(up))
            }
            "Floor" | "Ceiling" => {
                let near = x.round();
                let out = if self.gone(&(x - &near), slack) {
                    near
                } else if head == "Floor" {
                    x.floor()
                } else {
                    x.ceil()
                };
                out.with_precision(self.bits).value()
            }
            "Round" => {
                let low = x.floor();
                let gap = x - &low - self.float(0.5);
                // A tie goes to the even neighbour
                let up = if self.gone(&gap, slack) {
                    !is_zero(&(&low - (&low / &two).floor() * &two))
                } else {
                    !is_neg(&gap)
                };
                let out = if up { low + one } else { low };
                out.with_precision(self.bits).value()
            }
            "Erf" => {
                let out = self.erf(x)?;
                let flat = size(x) > 12;
                far = both(if flat { EXACT } else { slack }, self.step(&out) + 6);
                out
            }
            "Gamma" | "Factorial" => {
                let x = if head == "Gamma" { x.clone() } else { x + &one };
                let near = x.round();
                let gap = &x - &near;
                let pole = is_neg(&near) || is_zero(&near);
                if pole && self.gone(&gap, slack) {
                    return None;
                }
                let out = self.gamma(&x)?;
                let steep = if pole { 1 - size(&gap) } else { 2 };
                let by = size(&out) + steep.max(size(&x)) + 1;
                far = both(grown(slack, by), self.step(&out) + 6);
                out
            }
            "Zeta" => {
                if self.gone(&(x - &one), slack) {
                    return None;
                }
                let out = self.zeta(x)?;
                far = both(grown(slack, 2 * size(&out).max(1)), self.step(&out) + 6);
                out
            }
            _ => return None,
        };
        self.slack = match head {
            "Abs" => slack,
            "Sign" | "HeavisideTheta" | "UnitStep" | "Floor" | "Ceiling" | "Round" => EXACT,
            _ => both(far, self.step(&out)),
        };
        // Sin[Pi] and Log[1] come out as a speck of rounding
        if matches!(head, "Sin" | "Cos" | "Tan" | "Log" | "ArcCos" | "ArcCosh") {
            self.noisy |= self.cancels(&out, size(x).min(2));
        }
        Some(out)
    }

    pub fn holds(&mut self, e: &Expr, at: &Point) -> Option<bool> {
        match e {
            Sym(s) if &**s == "True" => Some(true),
            Sym(s) if &**s == "False" => Some(false),
            Call(head, args) => match &**head {
                "And" | "Or" => {
                    // One part can settle it, even next to a part without a value
                    let end = &**head == "Or";
                    let mut open = false;
                    for a in args {
                        match self.holds(a, at) {
                            Some(v) if v == end => return Some(end),
                            v => open |= v.is_none(),
                        }
                    }
                    (!open).then_some(!end)
                }
                "Not" => Some(!self.holds(&args[0], at)?),
                "Element" => Some(true),
                "Less" | "LessEqual" | "Equal" | "Unequal" => {
                    let before = std::mem::take(&mut self.reach);
                    let low = self.estimate(&args[0], at)?;
                    let slack = self.slack;
                    let gap = self.estimate(&args[1], at)? - low;
                    let slack = both(slack, self.slack);
                    let reach = self.reach;
                    self.reach = before.max(reach);
                    // A small absolute difference can still be exact, even at a branch boundary.
                    let same = self.gone(&gap, slack);
                    // Tanh[900] is not 1, but these bits cannot show it
                    if same && slack > EXACT && reach > self.bits / 2 {
                        return None;
                    }
                    Some(match &**head {
                        "Less" => !same && !is_neg(&gap),
                        "LessEqual" => same || !is_neg(&gap),
                        "Equal" => same,
                        _ => !same,
                    })
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn erf(&mut self, x: &Big) -> Option<Big> {
        let big = plain(x).abs();
        if big * big > self.bits as f64 * 0.7 + 10.0 {
            // The part left out is about E^(-x^2)
            self.note((big * big * 1.5) as usize);
            return Some(self.int(if is_neg(x) { -1 } else { 1 }));
        }
        let square = x * x;
        let mut term = x.clone();
        let mut sum = x.clone();
        for n in 1..100_000 {
            term = term * &square * self.int(2) / self.int(2 * n + 1);
            sum += &term;
            if size(&term) < size(&sum) - self.bits as isize {
                break;
            }
        }
        let down = self.exp(&-square)?;
        let root = self.pi().sqrt();
        Some(self.int(2) * sum * down / root)
    }

    // Spouge's formula, or a plain product at a whole number
    fn gamma(&mut self, x: &Big) -> Option<Big> {
        let near = plain(x);
        let nearest = x.round();
        let gap = x - &nearest;
        let whole = is_zero(&gap);
        if whole && near > 0.0 && near < 3000.0 {
            let all = (1..near as u64).map(IBig::from).product::<IBig>();
            return Some(Big::from(all).with_precision(self.bits).value());
        }
        if *x < self.float(0.5) {
            if whole {
                return None;
            }
            // Reflect once. Reducing before multiplying by Pi keeps the distance to the pole.
            let pi = self.pi();
            let (sine, _) = self.sin_cos(&(&pi * gap))?;
            let odd = !is_zero(&nearest) && nearest.repr().exponent() == 0;
            let sine = if odd { -sine } else { sine };
            let up = self.gamma(&(self.int(1) - x))?;
            return Some(pi / (sine * up));
        }
        let a = (self.bits as f64 * 0.38) as i64 + 6;
        let mut wide = Real::new(self.bits * 5 / 2 + 60);
        let z = x.clone().with_precision(wide.bits).value() - wide.int(1);
        let mut sum = (wide.pi() * wide.int(2)).sqrt();
        let mut fact = wide.int(1);
        for k in 1..a {
            if k > 1 {
                fact *= wide.int(k - 1);
            }
            let left = wide.int(a - k);
            let e = wide.exp(&left)?;
            let c = wide.whole_power(&left, k - 1)? * left.sqrt() * e / &fact;
            let part = c / (&z + wide.int(k));
            if k % 2 == 1 {
                sum += part;
            } else {
                sum -= part;
            }
        }
        let shifted = &z + wide.int(a);
        let half = wide.int(1) / wide.int(2);
        let log = wide.ln(&shifted)?;
        let front = wide.exp(&((&z + half) * log - &shifted))?;
        Some((front * sum).with_precision(self.bits).value())
    }

    // Borwein's formula
    fn zeta(&mut self, s: &Big) -> Option<Big> {
        let one = self.int(1);
        if *s <= one {
            return None;
        }
        let n = self.bits as i64 * 2 / 5 + 4;
        let mut d = vec![];
        let mut term = self.int(1);
        let mut sum = self.int(1);
        d.push(sum.clone());
        for i in 1..=n {
            term = term * self.int(4 * (n + i - 1) * (n - i + 1)) / self.int(2 * i * (2 * i - 1));
            sum += &term;
            d.push(sum.clone());
        }
        let mut out = self.int(0);
        for k in 0..n {
            let log = self.ln(&self.int(k + 1))?;
            let down = self.exp(&(-(s * log)))?;
            let part = (&d[k as usize] - &sum) * down;
            if k % 2 == 0 {
                out += part;
            } else {
                out -= part;
            }
        }
        let log2 = self.ln(&self.int(2))?;
        // Subtracting 1 after rounding the exponential loses the digits nearest the pole.
        let exponent = (&one - s) * log2;
        let front = if far_out(&exponent) {
            -one
        } else {
            self.ctx
                .exp_m1(exponent.repr(), Some(&mut self.cache))
                .ok()?
                .value()
        };
        Some(out / (sum * front))
    }
}

// Bits needed before a number may count as 0. About 960 digits
pub const FINE: usize = 3200;

// The most bits spent on one number
const MOST: usize = 60_000;

// The value with this many good digits. None if it does not exist or never settles.
// Everything can cancel at a low precision, so 0 means that at FINE bits nothing but the error was left.
// A number such as E^-6000 on the way needs more bits than that before a sum with it may count as 0.
pub fn settled(e: &Expr, at: &Point, digits: usize) -> Option<Big> {
    let want = digits * 10 / 3 + 8;
    let mut bits = want + 40;
    let mut last: Option<Big> = None;
    let mut fine = FINE;
    while bits < 3 * fine {
        let mut real = Real::new(bits);
        let mut point = at.clone();
        for v in point.values_mut().filter(|v| v.precision() > bits) {
            *v = v.clone().with_precision(bits).value();
        }
        let Some(v) = real.estimate(e, &point) else {
            // Next to 0 a root or a logarithm fails until enough digits are left
            if !(real.noisy || real.close) || bits >= fine {
                return None;
            }
            bits = (bits * 4).min(fine);
            last = None;
            continue;
        };
        fine = fine.max(real.reach.saturating_mul(2).saturating_add(FINE / 2));
        if real.blurred {
            bits = (bits * 8 / 5).max(real.reach.saturating_add(want)) + 40;
            if bits > MOST {
                return None;
            }
            last = None;
            continue;
        }
        let nothing = size(&v) <= real.slack;
        if nothing && (bits >= fine || real.slack <= EXACT && !real.close) {
            return Some(real.int(0));
        }
        if let Some(old) = &last
            && !nothing
            && size(&(&v - old)) < size(&v) - want as isize
        {
            return Some(v);
        }
        if fine > MOST && (bits > 8 * want || nothing || real.close) {
            return None;
        }
        // Only many digits tell a place right at an edge from one next to it
        if (nothing || real.close) && bits < fine {
            bits = (bits * 4).min(fine);
            last = None;
            continue;
        }
        last = Some(v);
        bits = bits * 8 / 5 + 40;
    }
    None
}

// Is there a value that is too large or too close to 0 to write out?
pub fn beyond(e: &Expr, at: &Point) -> bool {
    let mut real = Real::new(400);
    real.value(e, at).is_some() || real.huge
}

#[derive(Clone)]
pub enum End {
    At(Big),
    Up,
    Down,
}

const WORK: usize = 520;

// The integral to about 60 digits, or None if it does not settle.
// Tanh-sinh points crowd toward the ends, so a log or root there does no harm.
pub fn integral(f: &Expr, x: &Name, at: &Point, lo: &End, hi: &End) -> Option<Big> {
    let mut real = Real::new(WORK);
    let mut point = at.clone();
    let one = real.int(1);
    let half_pi = real.pi() / real.int(2);
    let fades = fades(f, x, at, lo, hi, &mut real);
    // Close to an end, parts such as E^x - 1 cancel, so those points get more digits
    let mut finer: Vec<Real> = [WORK, 900, 1400, 2600]
        .iter()
        .map(|b| Real::new(*b))
        .collect();
    let mut look = |point: &mut Point, place: Big| -> Option<Big> {
        let mut close = size(&place).min(0);
        for end in [lo, hi] {
            if let End::At(a) = end {
                close = close.min(size(&(&place - a)));
            }
        }
        let need = WORK + 3 * close.unsigned_abs();
        let level = [WORK + 30, 900, 1400]
            .iter()
            .position(|b| need <= *b)
            .unwrap_or(3);
        let bits = finer[level].bits;
        point.insert(x.clone(), place.with_precision(bits).value());
        finer[level].value(f, point)
    };
    // The last point came too close to an end to tell them apart
    let at_end = std::cell::Cell::new(false);
    let mut sample = |real: &mut Real, t: &Big| -> Option<Big> {
        let e = real.exp(t)?;
        let down = &one / &e;
        if fades {
            // The integrand already falls off like E^-x, so a milder map settles sooner
            let (step, weight) = match (lo, hi) {
                (End::Down, End::Up) => ((&e - &down) / real.int(2), (&e + &down) / real.int(2)),
                _ => {
                    let up = real.exp(&(t - &down))?;
                    let weight = &up * (&one + &down);
                    (up, weight)
                }
            };
            let place = match (lo, hi) {
                (End::At(a), _) => a + &step,
                (_, End::At(b)) => b - &step,
                _ => step,
            };
            if matches!(lo, End::At(a) if place == *a) || matches!(hi, End::At(b) if place == *b) {
                at_end.set(true);
                return Some(real.int(0));
            }
            return Some(look(&mut point, place)?.with_precision(WORK).value() * weight);
        }
        let s = &half_pi * (&e - &down) / real.int(2);
        let c = &half_pi * (&e + &down) / real.int(2);
        let (place, weight) = match (lo, hi) {
            (End::At(a), End::At(b)) => {
                let up = real.exp(&(&s * real.int(2)))?;
                let width = b - a;
                // Measured from the nearer end
                let near = &one / (&one + &up);
                let place = if is_neg(&s) {
                    a + &width * (&one - &near)
                } else {
                    b - &width * &near
                };
                if place == *a || place == *b {
                    at_end.set(true);
                    return Some(real.int(0));
                }
                let share = &near * (&one - &near) * real.int(2);
                (place, width * share * c)
            }
            (End::At(a), End::Up) => {
                let up = real.exp(&s)?;
                (a + &up, up * c)
            }
            (End::Down, End::At(b)) => {
                let up = real.exp(&s)?;
                (b - &up, up * c)
            }
            _ => {
                let up = real.exp(&s)?;
                let down = &one / &up;
                ((&up - &down) / real.int(2), (&up + &down) / real.int(2) * c)
            }
        };
        if let (End::At(a), _) = (lo, hi)
            && place == *a
        {
            at_end.set(true);
            return Some(real.int(0));
        }
        Some(look(&mut point, place)?.with_precision(WORK).value() * weight)
    };
    // Points that add less than this, next to all the others, no longer matter to 60 digits
    let tiny = -240;
    let middle = real.int(0);
    let mut sum = sample(&mut real, &middle)?;
    let mut bulk = sum.clone().abs();
    let mut ends = [f64::INFINITY; 2];
    let mut last: Option<Big> = None;
    let mut gap_before = 0isize;
    let far_end = if fades { 14.0 } else { 7.5 };
    for level in 0..10 {
        let step = 0.5f64.powi(level);
        let mut far = [0.0f64; 2];
        for (side, sign) in [(0usize, 1.0), (1, -1.0)] {
            let mut quiet = 0;
            let mut before = [isize::MIN; 2];
            let mut k = 1;
            loop {
                let t = k as f64 * step;
                if t > ends[side] || t > far_end {
                    break;
                }
                if level == 0 || k % 2 == 1 {
                    let t_exact = real.float(sign * t);
                    let part = match sample(&mut real, &t_exact) {
                        Some(p) => p.with_precision(WORK).value(),
                        // No value this far out does no harm once the points stopped to matter
                        None if quiet > 0 => break,
                        None => return None,
                    };
                    // Points that still grow right at the end mean that it never comes to rest
                    if at_end.replace(false) && level == 0 && quiet == 0 && before[1] > before[0] {
                        return None;
                    }
                    before = [before[1], size(&part)];
                    let small = before[1] < size(&bulk) + tiny;
                    bulk += part.clone().abs();
                    sum += part;
                    if small {
                        quiet += 1;
                        if quiet > 2 && level == 0 {
                            break;
                        }
                    } else {
                        quiet = 0;
                        far[side] = t;
                    }
                }
                k += 1;
            }
            if level == 0 {
                ends[side] = far[side] + 1.0;
            }
        }
        // Points that still matter at the very edge mean it does not come to rest
        if level == 0 && ends.iter().any(|e| *e > far_end - 0.1) {
            return None;
        }
        let total = &sum * real.float(step);
        if let Some(old) = &last {
            // Two halves that cancel leave nothing but rounding
            let gone = size(&bulk) - 1 - level as isize - 200;
            if level > 2 && size(&total) < gone && size(old) < gone {
                return Some(real.int(0));
            }
            let gap = size(&(&total - old)) - size(&total);
            if gap < -190 && gap_before < -40 {
                return Some(total);
            }
            // Each level doubles the digits at best, and there are ten
            let left = size(&(&total - old)) - size(&bulk) + level as isize;
            if level > 4 && left << (9 - level) > -95 {
                return None;
            }
            gap_before = gap;
        }
        last = Some(total);
    }
    None
}

// Does f fall off like E^-x or faster at each endless side?
fn fades(f: &Expr, x: &Name, at: &Point, lo: &End, hi: &End, real: &mut Real) -> bool {
    let mut sides = vec![];
    if matches!(hi, End::Up) {
        sides.push(1);
    }
    if matches!(lo, End::Down) {
        sides.push(-1);
    }
    let mut point = at.clone();
    for side in &sides {
        let mut sizes = vec![];
        for far in [1000, 2000, 4000] {
            point.insert(x.clone(), real.int(side * far));
            match real.value(f, &point) {
                Some(v) => sizes.push(size(&v)),
                None => return false,
            }
        }
        let falls = |a: isize, b: isize| b < -20 && (b < -(1 << 40) || b < a * 3 / 2);
        if !falls(sizes[0], sizes[1]) || !falls(sizes[1], sizes[2]) {
            return false;
        }
    }
    !sides.is_empty()
}

// Whole numbers, not all zero, that make the sum of n_i x_i vanish. Source: Bailey and Broadhurst, PSLQ
pub fn relation(x: &[Big], digits: usize, largest: i64) -> Option<Vec<i64>> {
    let n = x.len();
    let bits = digits * 10 / 3 + 60;
    let real = Real::new(bits);
    let fit = |v: &Big| v.clone().with_precision(bits).value();
    let tiny = -(digits as isize * 10 / 3);
    if x.iter().any(|v| size(v) < tiny) {
        return None;
    }
    let mut s = vec![real.int(0); n];
    let mut sum = real.int(0);
    for k in (0..n).rev() {
        sum += fit(&x[k]) * fit(&x[k]);
        s[k] = sum.sqrt();
    }
    let scale = s[0].clone();
    let mut y: Vec<Big> = x.iter().map(|v| fit(v) / &scale).collect();
    for v in &mut s {
        *v = &*v / &scale;
    }
    let mut h = vec![vec![real.int(0); n - 1]; n];
    for i in 0..n {
        for j in 0..n - 1 {
            if i == j {
                h[i][j] = &s[j + 1] / &s[j];
            } else if i > j {
                h[i][j] = -(&y[i] * &y[j]) / (&s[j] * &s[j + 1]);
            }
        }
    }
    let mut b = vec![vec![IBig::ZERO; n]; n];
    for (i, row) in b.iter_mut().enumerate() {
        row[i] = IBig::ONE;
    }
    let shrink = |h: &mut Vec<Vec<Big>>, y: &mut Vec<Big>, b: &mut Vec<Vec<IBig>>, from: usize| {
        for i in from..n {
            for j in (0..i.min(from + 1).min(n - 1)).rev() {
                // An exact 0 here means a relation is already found
                if is_zero(&h[j][j]) {
                    continue;
                }
                let t = (&h[i][j] / &h[j][j]).round();
                if is_zero(&t) {
                    continue;
                }
                let whole = t.to_int().value();
                let t = t.with_precision(bits).value();
                let yi = y[i].clone();
                y[j] += &t * yi;
                for k in 0..=j {
                    let part = &t * &h[j][k];
                    h[i][k] -= part;
                }
                for row in b.iter_mut() {
                    let part = &whole * &row[i];
                    row[j] += part;
                }
            }
        }
    };
    for i in 1..n {
        shrink(&mut h, &mut y, &mut b, i);
    }
    let gamma = (real.int(4) / real.int(3)).sqrt();
    for _ in 0..20_000 {
        let (mut m, mut best) = (0, real.int(0));
        let mut weight = gamma.clone();
        for (i, row) in h.iter().enumerate().take(n - 1) {
            let v = &weight * row[i].clone().abs();
            if v > best {
                best = v;
                m = i;
            }
            weight = &weight * &gamma;
        }
        y.swap(m, m + 1);
        h.swap(m, m + 1);
        for row in &mut b {
            row.swap(m, m + 1);
        }
        if m + 2 < n {
            let size = (&h[m][m] * &h[m][m] + &h[m][m + 1] * &h[m][m + 1]).sqrt();
            if is_zero(&size) {
                return None;
            }
            let (c, d) = (&h[m][m] / &size, &h[m][m + 1] / &size);
            for row in h.iter_mut().skip(m) {
                let (p, q) = (row[m].clone(), row[m + 1].clone());
                row[m] = &c * &p + &d * &q;
                row[m + 1] = &c * &q - &d * &p;
            }
        }
        shrink(&mut h, &mut y, &mut b, m + 1);
        for (j, v) in y.iter().enumerate() {
            if size(v) < tiny {
                let mut out = vec![];
                for row in &b {
                    let k = i64::try_from(row[j].clone()).ok()?;
                    if k.abs() > largest {
                        return None;
                    }
                    out.push(k);
                }
                return Some(out);
            }
        }
        // Nothing this small exists once the diagonal is this short
        let widest = (0..n - 1).map(|i| size(&h[i][i])).max().unwrap();
        if widest < -((largest as f64).log2() as isize) - 2 {
            return None;
        }
    }
    None
}
