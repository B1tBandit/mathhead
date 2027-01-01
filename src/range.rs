use super::{
    expr::{Call, Expr, Name, Num, Sym, call, int, small, sqrt},
    real::{beyond, settled},
};
use anyhow::{Result, bail};
use std::{
    collections::HashMap,
    f64::consts::{FRAC_2_SQRT_PI, PI},
};

// Holds every value a formula can take. It can be too wide, never too narrow.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Range {
    pub lo: f64,
    pub hi: f64,
    // The formula has a value at every point
    pub solid: bool,
    // It is never exactly 0
    pub off: bool,
}

const INF: f64 = f64::INFINITY;
pub const EVERY: Range = Range {
    lo: -INF,
    hi: INF,
    solid: true,
    off: false,
};
const NOTHING: Range = Range {
    lo: INF,
    hi: -INF,
    solid: false,
    off: true,
};

pub fn range(lo: f64, hi: f64) -> Range {
    Range {
        lo,
        hi,
        solid: true,
        off: lo > 0.0 || hi < 0.0,
    }
}

// The exact sum is s plus this. Source: Knuth, two-sum
fn sum_error(a: f64, b: f64, s: f64) -> f64 {
    let bb = s - a;
    (a - (s - bb)) + (b - bb)
}

fn add_down(a: f64, b: f64) -> f64 {
    let s = a + b;
    if s == INF {
        return f64::MAX;
    }
    if s == -INF || sum_error(a, b, s) >= 0.0 {
        return s;
    }
    s.next_down()
}

fn add_up(a: f64, b: f64) -> f64 {
    -add_down(-a, -b)
}

fn mul_down(a: f64, b: f64) -> f64 {
    if a == 0.0 || b == 0.0 {
        return 0.0;
    }
    let p = a * b;
    if p == INF {
        return if a.is_infinite() || b.is_infinite() {
            INF
        } else {
            f64::MAX
        };
    }
    if p == -INF {
        return p;
    }
    // Tiny products lose digits the check below cannot see
    if p.abs() < 1e-280 || a.mul_add(b, -p) < 0.0 {
        return p.next_down();
    }
    p
}

fn mul_up(a: f64, b: f64) -> f64 {
    -mul_down(-a, b)
}

fn div_down(a: f64, b: f64) -> f64 {
    if a == 0.0 {
        return 0.0;
    }
    if b.is_infinite() {
        return -INF;
    }
    let q = a / b;
    if q == INF {
        return if a.is_infinite() { INF } else { f64::MAX };
    }
    if q == -INF {
        return q;
    }
    let left = -q.mul_add(b, -a);
    let exact = left == 0.0 && a.abs() > 1e-280;
    if exact || a.abs() > 1e-280 && (left > 0.0) == (b > 0.0) && q.abs() > 1e-280 {
        return q;
    }
    q.next_down()
}

fn div_up(a: f64, b: f64) -> f64 {
    -div_down(-a, b)
}

// The functions below are good to about one step. Four steps leave plenty of room
fn low(x: f64) -> f64 {
    if x == INF {
        return f64::MAX;
    }
    x.next_down().next_down().next_down().next_down()
}

fn high(x: f64) -> f64 {
    -low(-x)
}

impl Range {
    pub fn point(x: f64) -> Range {
        Range {
            lo: x,
            hi: x,
            solid: true,
            off: x != 0.0,
        }
    }

    pub fn empty(&self) -> bool {
        self.lo > self.hi
    }

    pub fn width(&self) -> f64 {
        self.hi - self.lo
    }

    pub fn middle(&self) -> f64 {
        if self.lo == -INF && self.hi == INF {
            return 0.0;
        }
        if self.hi == INF {
            return if self.lo < 0.0 {
                0.0
            } else {
                (self.lo * 2.0).clamp(1.0, f64::MAX)
            };
        }
        if self.lo == -INF {
            return if self.hi > 0.0 {
                0.0
            } else {
                (self.hi * 2.0).clamp(-f64::MAX, -1.0)
            };
        }
        // Wide ranges split by size, so 0 to 1e9 does not take forever near 0
        if self.lo > 0.0 && self.hi / self.lo > 1e4 {
            return self.lo.sqrt() * self.hi.sqrt();
        }
        if self.hi < 0.0 && self.lo / self.hi > 1e4 {
            return -((-self.lo).sqrt() * (-self.hi).sqrt());
        }
        self.lo / 2.0 + self.hi / 2.0
    }

    fn keep(mut self, solid: bool, off: bool) -> Range {
        self.solid = solid;
        self.off = off || self.lo > 0.0 || self.hi < 0.0;
        self
    }

    pub fn neg(self) -> Range {
        Range {
            lo: -self.hi,
            hi: -self.lo,
            ..self
        }
    }

    pub fn add(self, b: Range) -> Range {
        if self.empty() || b.empty() {
            return NOTHING;
        }
        let one_side = self.lo >= 0.0 && b.lo >= 0.0 || self.hi <= 0.0 && b.hi <= 0.0;
        range(add_down(self.lo, b.lo), add_up(self.hi, b.hi))
            .keep(self.solid && b.solid, one_side && (self.off || b.off))
    }

    pub fn mul(self, b: Range) -> Range {
        if self.empty() || b.empty() {
            return NOTHING;
        }
        let lo = mul_down(self.lo, b.lo)
            .min(mul_down(self.lo, b.hi))
            .min(mul_down(self.hi, b.lo))
            .min(mul_down(self.hi, b.hi));
        let hi = mul_up(self.lo, b.lo)
            .max(mul_up(self.lo, b.hi))
            .max(mul_up(self.hi, b.lo))
            .max(mul_up(self.hi, b.hi));
        range(lo, hi).keep(self.solid && b.solid, self.off && b.off)
    }

    pub fn flip(self) -> Range {
        if self.empty() {
            return NOTHING;
        }
        if self.lo > 0.0 || self.hi < 0.0 {
            let lo = if self.hi == INF {
                0.0
            } else {
                div_down(1.0, self.hi)
            };
            let hi = if self.lo == -INF {
                0.0
            } else {
                div_up(1.0, self.lo)
            };
            return range(lo, hi).keep(self.solid, true);
        }
        if self.lo == 0.0 && self.hi == 0.0 {
            return NOTHING;
        }
        let solid = self.solid && self.off;
        if self.lo == 0.0 {
            let lo = if self.hi == INF {
                0.0
            } else {
                div_down(1.0, self.hi)
            };
            return range(lo, INF).keep(solid, true);
        }
        if self.hi == 0.0 {
            let hi = if self.lo == -INF {
                0.0
            } else {
                div_up(1.0, self.lo)
            };
            return range(-INF, hi).keep(solid, true);
        }
        EVERY.keep(solid, true)
    }

    pub fn over(self, b: Range) -> Range {
        let plain = b.lo > 0.0 || b.hi < 0.0;
        if self.empty() || b.empty() || !plain || b.width() == INF || self.width() == INF {
            return self.mul(b.flip());
        }
        let lo = div_down(self.lo, b.lo)
            .min(div_down(self.lo, b.hi))
            .min(div_down(self.hi, b.lo))
            .min(div_down(self.hi, b.hi));
        let hi = div_up(self.lo, b.lo)
            .max(div_up(self.lo, b.hi))
            .max(div_up(self.hi, b.lo))
            .max(div_up(self.hi, b.hi));
        range(lo, hi).keep(self.solid && b.solid, self.off)
    }

    pub fn whole_power(self, k: i32) -> Range {
        if self.empty() {
            return NOTHING;
        }
        if k == 0 {
            return Range::point(1.0).keep(self.solid && self.off, true);
        }
        if k < 0 {
            return self.whole_power(-k).flip();
        }
        let grow = |x: f64, up: bool| {
            let mut out = 1.0;
            for _ in 0..k {
                out = if up { mul_up(out, x) } else { mul_down(out, x) };
            }
            out
        };
        let (a, b) = (self.lo.abs(), self.hi.abs());
        let r = if k % 2 == 0 {
            let near = if self.lo <= 0.0 && self.hi >= 0.0 {
                0.0
            } else {
                a.min(b)
            };
            range(grow(near, false), grow(a.max(b), true))
        } else {
            let side = |x: f64, up: bool| {
                if x < 0.0 { -grow(-x, !up) } else { grow(x, up) }
            };
            range(side(self.lo, false), side(self.hi, true))
        };
        r.keep(self.solid, self.off)
    }

    pub fn sqrt(self) -> Range {
        if self.empty() || self.hi < 0.0 {
            return NOTHING;
        }
        let part = |x: f64, up: bool| {
            if x <= 0.0 {
                return 0.0;
            }
            let r = x.sqrt();
            if r.is_infinite() || x < 1e-280 {
                return if up {
                    r.next_up()
                } else {
                    r.next_down().clamp(0.0, f64::MAX)
                };
            }
            let left = -r.mul_add(r, -x);
            if up && left > 0.0 {
                r.next_up()
            } else if !up && left < 0.0 {
                r.next_down()
            } else {
                r
            }
        };
        range(part(self.lo, false), part(self.hi, true))
            .keep(self.solid && self.lo >= 0.0, self.off)
    }

    pub fn exp(self) -> Range {
        if self.empty() {
            return NOTHING;
        }
        let f = |x: f64, up: bool| {
            if x == 0.0 {
                return 1.0;
            }
            let y = libm::exp(x);
            if up { high(y) } else { low(y).max(0.0) }
        };
        let hi = if self.hi == INF {
            INF
        } else {
            f(self.hi, true)
        };
        range(f(self.lo, false), hi).keep(self.solid, true)
    }

    pub fn ln(self) -> Range {
        if self.empty() || self.hi <= 0.0 {
            return NOTHING;
        }
        let f = |x: f64, up: bool| {
            if x <= 0.0 {
                return -INF;
            }
            if x == 1.0 || x == INF {
                return if x == INF { INF } else { 0.0 };
            }
            let y = libm::log(x);
            if up { high(y) } else { low(y) }
        };
        let solid = self.solid && (self.lo > 0.0 || self.lo == 0.0 && self.off);
        range(f(self.lo, false), f(self.hi, true)).keep(solid, false)
    }

    // A function that only rises, and is 0 only at 0
    fn rising(self, f: fn(f64) -> f64, bottom: f64, top: f64) -> Range {
        if self.empty() {
            return NOTHING;
        }
        let at = |x: f64, up: bool| {
            if x == 0.0 {
                return 0.0;
            }
            let y = f(x);
            if up {
                high(y).min(top)
            } else {
                low(y).max(bottom)
            }
        };
        let (mut lo, mut hi) = (at(self.lo, false), at(self.hi, true));
        if self.lo > 0.0 {
            lo = lo.max(0.0);
        }
        if self.hi < 0.0 {
            hi = hi.min(0.0);
        }
        range(lo, hi).keep(self.solid, self.off)
    }

    // Does the range hold a point at `first` plus any whole number of turns?
    fn passes(self, first: f64) -> bool {
        let turn = std::f64::consts::TAU;
        let (a, b) = ((self.lo - first) / turn, (self.hi - first) / turn);
        let slack = 1e-12 * (1.0 + a.abs().max(b.abs()));
        (a - slack).ceil() <= (b + slack).floor()
    }

    pub fn sin(self) -> Range {
        if self.empty() {
            return NOTHING;
        }
        if self.width() > 6.2 || self.lo.abs().max(self.hi.abs()) > 1e9 {
            return range(-1.0, 1.0).keep(self.solid, false);
        }
        let half = std::f64::consts::FRAC_PI_2;
        let f = |x: f64| {
            if x == 0.0 {
                (0.0, 0.0)
            } else {
                (low(libm::sin(x)), high(libm::sin(x)))
            }
        };
        let (a, b) = (f(self.lo), f(self.hi));
        let lo = if self.passes(-half) {
            -1.0
        } else {
            a.0.min(b.0).max(-1.0)
        };
        let hi = if self.passes(half) {
            1.0
        } else {
            a.1.max(b.1).min(1.0)
        };
        let near = self.lo > -PI && self.hi < PI;
        range(lo, hi).keep(self.solid, near && self.off)
    }

    pub fn cos(self) -> Range {
        if self.empty() {
            return NOTHING;
        }
        if self.width() > 6.2 || self.lo.abs().max(self.hi.abs()) > 1e9 {
            return range(-1.0, 1.0).keep(self.solid, false);
        }
        let f = |x: f64| {
            if x == 0.0 {
                (1.0, 1.0)
            } else {
                (low(libm::cos(x)), high(libm::cos(x)))
            }
        };
        let (a, b) = (f(self.lo), f(self.hi));
        let lo = if self.passes(std::f64::consts::PI) {
            -1.0
        } else {
            a.0.min(b.0).max(-1.0)
        };
        let hi = if self.passes(0.0) {
            1.0
        } else {
            a.1.max(b.1).min(1.0)
        };
        range(lo, hi).keep(self.solid, false)
    }

    fn tan(self) -> Range {
        if self.empty() {
            return NOTHING;
        }
        let half = std::f64::consts::FRAC_PI_2;
        if self.width() > 3.1
            || self.passes(half)
            || self.passes(-half)
            || self.lo.abs().max(self.hi.abs()) > 1e9
        {
            return EVERY.keep(false, false);
        }
        let f = |x: f64, up: bool| {
            if x == 0.0 {
                return 0.0;
            }
            let y = libm::tan(x);
            if up { high(y) } else { low(y) }
        };
        let near = self.lo > -1.57 && self.hi < 1.57;
        range(f(self.lo, false), f(self.hi, true)).keep(self.solid, near && self.off)
    }

    pub fn abs(self) -> Range {
        if self.empty() {
            return NOTHING;
        }
        if self.lo >= 0.0 {
            return self;
        }
        if self.hi <= 0.0 {
            return self.neg();
        }
        range(0.0, self.hi.max(-self.lo)).keep(self.solid, self.off)
    }

    pub fn cut(self, b: Range) -> Range {
        Range {
            lo: self.lo.max(b.lo),
            hi: self.hi.min(b.hi),
            solid: self.solid || b.solid,
            off: self.off || b.off,
        }
    }

    fn atan2(self, x: Range) -> Range {
        let y = self;
        if y.empty() || x.empty() {
            return NOTHING;
        }
        let pi = high(std::f64::consts::PI);
        let solid = y.solid && x.solid;
        if x.lo <= 0.0 && y.lo <= 0.0 && y.hi >= 0.0 {
            // The box touches the jump, or the center where there is no angle
            let center = x.hi >= 0.0;
            // Above the jump, or right on it, the angle comes up to Pi
            let lo = match y.lo == 0.0 {
                true if center => 0.0,
                true => low(libm::atan2(y.hi.abs(), x.hi)),
                false => -pi,
            };
            return range(lo, pi).keep(solid && (!center || y.off || x.off), y.off);
        }
        let (mut lo, mut hi) = (INF, -INF);
        for a in [y.lo, y.hi] {
            for b in [x.lo, x.hi] {
                let v = libm::atan2(a, b);
                lo = lo.min(low(v));
                hi = hi.max(high(v));
            }
        }
        if y.lo == 0.0 && x.lo > 0.0 {
            lo = 0.0;
        }
        if y.hi == 0.0 && x.lo > 0.0 {
            hi = 0.0;
        }
        range(lo, hi).keep(solid, x.lo > 0.0 && y.off)
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Job {
    Known(Range),
    Letter(usize),
    Add(usize, usize),
    Mul(usize, usize),
    Over(usize, usize),
    Whole(usize, i32),
    Power(usize, usize),
    One(One, usize),
    Two(Two, usize, usize),
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum One {
    Sqrt,
    Exp,
    Ln,
    Sin,
    Cos,
    Tan,
    ArcSin,
    ArcCos,
    ArcTan,
    Sinh,
    Cosh,
    Tanh,
    ArcSinh,
    ArcTanh,
    Erf,
    Abs,
    Sign,
    Step,
    Theta,
    Floor,
    Ceiling,
    Round,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Two {
    Max,
    Min,
    Atan2,
}

// A formula as a list of steps, quick to run on many boxes
#[derive(Clone, Debug)]
pub struct Tape {
    jobs: Vec<Job>,
    code: Option<&'static str>,
}

pub fn number_range(e: &Expr) -> Result<Range> {
    if let Num(n) = e {
        use dashu::base::Approximation::*;
        return Ok(match n.to_f64() {
            Exact(x) => Range::point(x),
            Inexact(x, _) => range(x.next_down(), x.next_up()),
        });
    }
    let Some(v) = settled(e, &Default::default(), 40) else {
        if beyond(e, &Default::default()) {
            bail!("{e} is too large or too close to 0 to work with");
        }
        bail!("{e} has no value");
    };
    let x = v.to_f64().value();
    Ok(range(x.next_down(), x.next_up()))
}

impl Tape {
    pub fn new(e: &Expr, letters: &[Name]) -> Result<Tape> {
        Self::build(e, letters, None)
    }

    pub fn for_code(e: &Expr, letters: &[Name], ty: &'static str) -> Result<Tape> {
        Self::build(e, letters, Some(ty))
    }

    fn build(e: &Expr, letters: &[Name], code: Option<&'static str>) -> Result<Tape> {
        let mut tape = Tape { jobs: vec![], code };
        tape.push(e, letters, &mut HashMap::new())?;
        Ok(tape)
    }

    fn job(&mut self, j: Job) -> usize {
        self.jobs.push(j);
        self.jobs.len() - 1
    }

    fn push(
        &mut self,
        e: &Expr,
        letters: &[Name],
        seen: &mut HashMap<Expr, usize>,
    ) -> Result<usize> {
        if let Some(i) = seen.get(e) {
            return Ok(*i);
        }
        let i = self.push_new(e, letters, seen)?;
        seen.insert(e.clone(), i);
        Ok(i)
    }

    fn push_new(
        &mut self,
        e: &Expr,
        letters: &[Name],
        seen: &mut HashMap<Expr, usize>,
    ) -> Result<usize> {
        if let Some(ty) = self.code {
            if e.args().is_empty() && e.letters().is_empty() {
                let x = match e {
                    Num(n) => n.to_f64().value(),
                    _ => number_range(e)?.middle(),
                };
                return Ok(self.job(Job::Known(Range::point(super::rust::round(x, ty)))));
            }
        } else if e.letters().is_empty() {
            let r = number_range(e)?;
            return Ok(self.job(Job::Known(r)));
        }
        let (head, args) = match e {
            Sym(s) => {
                let Some(i) = letters.iter().position(|l| l == s) else {
                    bail!("No range for {s}");
                };
                return Ok(self.job(Job::Letter(i)));
            }
            Call(head, args) => (&**head, args),
            _ => bail!("Cannot bound {e}"),
        };
        match head {
            "Plus" => {
                let ordered;
                let args = if self.code.is_some() {
                    ordered = super::rust::ordered_terms(args);
                    &ordered
                } else {
                    args
                };
                let mut out = self.push(&args[0], letters, seen)?;
                for a in &args[1..] {
                    let b = self.push(a, letters, seen)?;
                    out = self.job(Job::Add(out, b));
                }
                Ok(out)
            }
            "Times" => {
                let (mut top, mut bottom) = (None, None);
                let mut factors = &args[..];
                if let Some(ty) = self.code
                    && let [Num(n), tail @ ..] = factors
                {
                    let (up, down) = super::rust::coefficient(n, ty);
                    if !up.is_one() {
                        top = Some(self.push(&up, letters, seen)?);
                    }
                    if let Some(down) = down {
                        bottom = Some(self.push(&down, letters, seen)?);
                    }
                    factors = tail;
                }
                for a in factors {
                    let (b, k) = a.base_power();
                    let down = k.num().is_some_and(super::expr::negative)
                        && (self.code.is_none() || !b.is_sym("E"));
                    let part = if down && self.code.is_some() {
                        if k == int(-1) {
                            b
                        } else {
                            super::expr::raw("Power", vec![b, -k])
                        }
                    } else if down {
                        super::expr::pow(b, -k)
                    } else {
                        a.clone()
                    };
                    let i = self.push(&part, letters, seen)?;
                    let side = if down { &mut bottom } else { &mut top };
                    *side = Some(match *side {
                        None => i,
                        Some(j) => self.job(Job::Mul(j, i)),
                    });
                }
                let top = match top {
                    Some(t) => t,
                    None => self.job(Job::Known(Range::point(1.0))),
                };
                Ok(match bottom {
                    Some(b) => self.job(Job::Over(top, b)),
                    None => top,
                })
            }
            "Power" => {
                if self.code.is_some() {
                    if args[0].is_sym("E") {
                        let b = self.push(&args[1], letters, seen)?;
                        return Ok(self.job(Job::One(One::Exp, b)));
                    }
                    if args[1].num().is_some_and(super::expr::negative) {
                        let down = if args[1] == int(-1) {
                            args[0].clone()
                        } else {
                            super::expr::raw("Power", vec![args[0].clone(), -&args[1]])
                        };
                        let top = self.job(Job::Known(Range::point(1.0)));
                        let bottom = self.push(&down, letters, seen)?;
                        return Ok(self.job(Job::Over(top, bottom)));
                    }
                }
                let a = self.push(&args[0], letters, seen)?;
                if let Num(n) = &args[1] {
                    if let Some(k) = small(n).filter(|k| k.abs() < 400) {
                        return Ok(self.job(Job::Whole(a, k as i32)));
                    }
                    if *n.denominator() == 2u8.into()
                        && let Some(k) =
                            small(&(n * dashu::rational::RBig::from(2))).filter(|k| k.abs() < 400)
                    {
                        let r = self.job(Job::One(One::Sqrt, a));
                        return Ok(if k == 1 {
                            r
                        } else {
                            self.job(Job::Whole(r, k as i32))
                        });
                    }
                }
                let b = self.push(&args[1], letters, seen)?;
                if args[0].is_sym("E") {
                    return Ok(self.job(Job::One(One::Exp, b)));
                }
                Ok(self.job(Job::Power(a, b)))
            }
            "Max" | "Min" => {
                let two = if head == "Max" { Two::Max } else { Two::Min };
                let mut out = self.push(&args[0], letters, seen)?;
                for a in &args[1..] {
                    let b = self.push(a, letters, seen)?;
                    out = self.job(Job::Two(two, out, b));
                }
                Ok(out)
            }
            "ArcTan" if args.len() == 2 => {
                let (x, y) = (
                    self.push(&args[0], letters, seen)?,
                    self.push(&args[1], letters, seen)?,
                );
                Ok(self.job(Job::Two(Two::Atan2, y, x)))
            }
            "Mod" => {
                // Keep the division even for x/x. Mod has no value where the divisor is 0.
                let x = self.push(&args[0], letters, seen)?;
                let n = self.push(&args[1], letters, seen)?;
                let ratio = self.job(Job::Over(x, n));
                let turns = self.job(Job::One(One::Floor, ratio));
                let multiple = self.job(Job::Mul(n, turns));
                let minus = self.job(Job::Known(Range::point(-1.0)));
                let rest = self.job(Job::Mul(minus, multiple));
                Ok(self.job(Job::Add(x, rest)))
            }
            "ArcCosh" => {
                let x = &args[0];
                let root = sqrt(x * x - int(1));
                self.push(&call("Log", vec![x + root]), letters, seen)
            }
            _ if args.len() == 1 => {
                let one = match head {
                    "Log" => One::Ln,
                    "Sin" => One::Sin,
                    "Cos" => One::Cos,
                    "Tan" => One::Tan,
                    "ArcSin" => One::ArcSin,
                    "ArcCos" => One::ArcCos,
                    "ArcTan" => One::ArcTan,
                    "Sinh" => One::Sinh,
                    "Cosh" => One::Cosh,
                    "Tanh" => One::Tanh,
                    "ArcSinh" => One::ArcSinh,
                    "ArcTanh" => One::ArcTanh,
                    "Erf" => One::Erf,
                    "Abs" => One::Abs,
                    "Sign" => One::Sign,
                    "UnitStep" => One::Step,
                    "HeavisideTheta" => One::Theta,
                    "Round" => One::Round,
                    "Floor" => One::Floor,
                    "Ceiling" => One::Ceiling,
                    _ => bail!("Cannot bound {head}"),
                };
                let a = self.push(&args[0], letters, seen)?;
                Ok(self.job(Job::One(one, a)))
            }
            _ => bail!("Cannot bound {head}"),
        }
    }

    // Every step on a whole box. The last one is the formula itself
    pub fn run(&self, at: &[Range], out: &mut Vec<Range>) -> Range {
        out.clear();
        for j in &self.jobs {
            let mut r = match *j {
                Job::Known(r) => r,
                Job::Letter(i) => at[i],
                Job::Add(a, b) => out[a].add(out[b]),
                Job::Mul(a, b) if a == b => out[a].whole_power(2),
                Job::Mul(a, b) => out[a].mul(out[b]),
                Job::Over(a, b) => out[a].over(out[b]),
                Job::Whole(a, k) => out[a].whole_power(k),
                Job::Power(a, b) => power(out[a], out[b]),
                Job::One(f, a) => one(f, out[a]),
                Job::Two(Two::Max, a, b) => pick(out[a], out[b], true),
                Job::Two(Two::Min, a, b) => pick(out[a], out[b], false),
                Job::Two(Two::Atan2, a, b) => out[a].atan2(out[b]),
            };
            if let Some(ty) = self.code {
                r.lo = super::rust::round(r.lo, ty);
                r.hi = super::rust::round(r.hi, ty);
                r.off = r.lo > 0.0 || r.hi < 0.0;
            }
            out.push(r);
        }
        *out.last().unwrap()
    }

    // How fast the formula can change along each letter. None where it can jump or its slope has no limit
    pub fn slopes(&self, seen: &[Range], count: usize) -> Option<Vec<Range>> {
        let zero = Range::point(0.0);
        let unit = Range::point(1.0);
        let mut back = vec![zero; self.jobs.len()];
        *back.last_mut().unwrap() = unit;
        let mut out = vec![zero; count];
        for (i, j) in self.jobs.iter().enumerate().rev() {
            let d = back[i];
            if d.lo == 0.0 && d.hi == 0.0 {
                continue;
            }
            if !seen[i].solid || d.width().is_nan() || d.width() == INF {
                return None;
            }
            let mut send = |a: usize, s: Range| back[a] = back[a].add(d.mul(s));
            match *j {
                Job::Known(_) => {}
                Job::Letter(k) => out[k] = out[k].add(d),
                Job::Add(a, b) => {
                    send(a, unit);
                    send(b, unit);
                }
                Job::Mul(a, b) => {
                    send(a, seen[b]);
                    send(b, seen[a]);
                }
                Job::Over(a, b) => {
                    let f = seen[b].flip();
                    send(a, f);
                    send(b, seen[i].mul(f).neg());
                }
                Job::Whole(a, k) => {
                    if k != 0 {
                        send(a, seen[a].whole_power(k - 1).mul(Range::point(k as f64)));
                    }
                }
                Job::Power(a, b) => {
                    if !matches!(self.jobs[b], Job::Known(_)) {
                        send(b, seen[i].mul(seen[a].ln()));
                    }
                    let less = seen[b].add(Range::point(-1.0));
                    send(a, power(seen[a], less).mul(seen[b]));
                }
                Job::One(f, a) => send(a, one_slope(f, seen[a], seen[i])?),
                Job::Two(Two::Max | Two::Min, a, b) => {
                    let max = matches!(*j, Job::Two(Two::Max, ..));
                    let (x, y) = (seen[a], seen[b]);
                    let part = range(0.0, 1.0);
                    let (first, second) = if x.lo >= y.hi {
                        (max, !max)
                    } else if x.hi <= y.lo {
                        (!max, max)
                    } else {
                        send(a, part);
                        send(b, part);
                        continue;
                    };
                    if first {
                        send(a, unit);
                    }
                    if second {
                        send(b, unit);
                    }
                }
                Job::Two(Two::Atan2, a, b) => {
                    let (y, x) = (seen[a], seen[b]);
                    if x.lo <= 0.0 && y.lo <= 0.0 && y.hi >= 0.0 {
                        return None;
                    }
                    let r = x.whole_power(2).add(y.whole_power(2)).flip();
                    send(a, x.mul(r));
                    send(b, y.mul(r).neg());
                }
            }
        }
        out.iter()
            .all(|r| r.lo.is_finite() && r.hi.is_finite())
            .then_some(out)
    }

    // Shrink the box to where the formula can reach the wanted range. False means nowhere
    pub fn narrow(&self, want: Range, at: &mut [Range], seen: &mut [Range]) -> bool {
        let last = seen.len() - 1;
        seen[last] = seen[last].cut(want);
        for i in (0..self.jobs.len()).rev() {
            let r = seen[i];
            if r.empty() {
                return false;
            }
            match self.jobs[i] {
                Job::Letter(k) => {
                    at[k] = Range {
                        solid: true,
                        ..at[k].cut(r)
                    };
                    if at[k].empty() || at[k].lo == 0.0 && at[k].hi == 0.0 && at[k].off {
                        return false;
                    }
                }
                Job::Add(a, b) => {
                    let (x, y) = (seen[a], seen[b]);
                    seen[a] = shrink(x, loose(r).add(loose(y).neg()));
                    seen[b] = shrink(y, loose(r).add(loose(x).neg()));
                }
                Job::Mul(a, b) if a != b => {
                    let (x, y) = (seen[a], seen[b]);
                    if y.lo > 0.0 || y.hi < 0.0 {
                        seen[a] = shrink(x, loose(r).over(loose(y)));
                    }
                    if x.lo > 0.0 || x.hi < 0.0 {
                        seen[b] = shrink(y, loose(r).over(loose(x)));
                    }
                }
                Job::Over(a, b) => {
                    let (x, y) = (seen[a], seen[b]);
                    seen[a] = shrink(x, loose(r).mul(loose(y)));
                    if (r.lo > 0.0 || r.hi < 0.0) && (x.lo > 0.0 || x.hi < 0.0) {
                        seen[b] = shrink(y, loose(x).over(loose(r)));
                    }
                }
                Job::Whole(a, k) if k > 0 => {
                    let x = seen[a];
                    let root = |v: f64| {
                        // Exactly, or 0 itself would fall outside
                        if v == 0.0 {
                            return 0.0;
                        }
                        let y = libm::pow(v, 1.0 / k as f64);
                        // Wide enough to cover the rounding of 1/k and of the power
                        y * (1.0 + 1e-12) + 1e-300
                    };
                    if k % 2 == 0 {
                        if r.hi < INF {
                            let far = root(r.hi.max(0.0));
                            seen[a] = shrink(x, range(-far, far));
                        }
                        if r.lo > 0.0 && x.lo >= 0.0 {
                            let near = root(r.lo) * (1.0 - 3e-12);
                            seen[a] = shrink(seen[a], range(near, INF));
                        }
                    } else {
                        let side = |v: f64, up: bool| {
                            if v.is_infinite() {
                                return v;
                            }
                            let s = root(v.abs());
                            let t = s * (1.0 - 3e-12);
                            match (v < 0.0, up) {
                                (false, true) => s,
                                (false, false) => t.max(0.0),
                                (true, true) => -t,
                                (true, false) => -s,
                            }
                        };
                        seen[a] = shrink(x, range(side(r.lo, false), side(r.hi, true)));
                    }
                }
                Job::One(One::Sqrt, a) => {
                    let mut far = loose(r).whole_power(2);
                    if r.lo <= 0.0 {
                        far.lo = 0.0;
                    }
                    seen[a] = shrink(seen[a], far);
                }
                Job::One(One::Exp, a) => {
                    let back = Range {
                        off: true,
                        ..loose(r)
                    };
                    seen[a] = shrink(seen[a], back.ln());
                }
                Job::One(One::Ln, a) => seen[a] = shrink(seen[a], loose(r).exp()),
                Job::One(One::Abs, a) => seen[a] = shrink(seen[a], range(-r.hi, r.hi)),
                _ => {}
            }
        }
        true
    }

    // Every step at one place, rounded the way the code that runs it would
    pub fn steps(&self, at: &[f64], out: &mut Vec<f64>, round: impl Fn(f64) -> f64) -> f64 {
        out.clear();
        for j in &self.jobs {
            out.push(round(match *j {
                Job::Known(r) => r.middle(),
                Job::Letter(i) => at[i],
                Job::Add(a, b) => out[a] + out[b],
                Job::Mul(a, b) => out[a] * out[b],
                Job::Over(a, b) => out[a] / out[b],
                Job::Whole(a, k) => out[a].powi(k),
                Job::Power(a, b) => libm::pow(out[a], out[b]),
                Job::One(f, a) => {
                    let x = out[a];
                    match f {
                        One::Sqrt => x.sqrt(),
                        One::Exp => libm::exp(x),
                        One::Ln => libm::log(x),
                        One::Sin => libm::sin(x),
                        One::Cos => libm::cos(x),
                        One::Tan => libm::tan(x),
                        One::ArcSin => libm::asin(x),
                        One::ArcCos => libm::acos(x),
                        One::ArcTan => libm::atan(x),
                        One::Sinh => libm::sinh(x),
                        One::Cosh => libm::cosh(x),
                        One::Tanh => libm::tanh(x),
                        One::ArcSinh => libm::asinh(x),
                        One::ArcTanh => libm::atanh(x),
                        One::Erf => libm::erf(x),
                        One::Abs => x.abs(),
                        One::Sign => {
                            if x == 0.0 {
                                0.0
                            } else {
                                x.signum()
                            }
                        }
                        One::Theta if x == 0.0 => f64::NAN,
                        One::Step | One::Theta => f64::from(x >= 0.0),
                        One::Floor => x.floor(),
                        One::Ceiling => x.ceil(),
                        One::Round => x.round_ties_even(),
                    }
                }
                Job::Two(Two::Max, a, b) => out[a].max(out[b]),
                Job::Two(Two::Min, a, b) => out[a].min(out[b]),
                Job::Two(Two::Atan2, a, b) => libm::atan2(out[a] + 0.0, out[b]),
            }));
        }
        *out.last().unwrap()
    }

    // The letters behind the first step that is not fine. In a fraction only the bottom counts
    pub fn behind(
        &self,
        seen: &[Range],
        letters: usize,
        fine: impl Fn(&Range) -> bool,
    ) -> Vec<bool> {
        let mut out = vec![false; letters];
        let Some(last) = seen.iter().position(|r| !fine(r)) else {
            return out;
        };
        let mut used = vec![false; last + 1];
        used[last] = true;
        for i in (0..=last).rev() {
            if !used[i] {
                continue;
            }
            match self.jobs[i] {
                Job::Known(_) => {}
                Job::Letter(k) => out[k] = true,
                Job::Whole(a, _) | Job::One(_, a) => used[a] = true,
                Job::Over(_, b) if i == last => used[b] = true,
                Job::Add(a, b)
                | Job::Mul(a, b)
                | Job::Over(a, b)
                | Job::Power(a, b)
                | Job::Two(_, a, b) => {
                    used[a] = true;
                    used[b] = true;
                }
            }
        }
        out
    }
}

// For working backwards, only the ends matter
fn loose(r: Range) -> Range {
    Range {
        solid: true,
        off: r.lo > 0.0 || r.hi < 0.0,
        ..r
    }
}

fn shrink(x: Range, to: Range) -> Range {
    let (lo, hi) = (x.lo.max(to.lo), x.hi.min(to.hi));
    Range {
        lo,
        hi,
        solid: x.solid,
        off: x.off || lo > 0.0 || hi < 0.0,
    }
}

fn pick(a: Range, b: Range, max: bool) -> Range {
    if a.empty() || b.empty() {
        return NOTHING;
    }
    let r = if max {
        range(a.lo.max(b.lo), a.hi.max(b.hi))
    } else {
        range(a.lo.min(b.lo), a.hi.min(b.hi))
    };
    r.keep(a.solid && b.solid, a.off && b.off)
}

// Below 0, x^y only has a value where y is whole
fn power(x: Range, y: Range) -> Range {
    let up = upper_power(x, y);
    let (first, last) = (y.lo.ceil(), y.hi.floor());
    if x.empty() || y.empty() || x.lo >= 0.0 || first > last {
        return up;
    }
    let mirror = Range {
        lo: (-x.hi).max(0.0),
        hi: -x.lo,
        solid: x.solid,
        off: x.off || x.hi < 0.0,
    };
    let size = upper_power(mirror, range(first, last));
    let down = if first < last {
        range(-size.hi, size.hi).keep(false, size.off)
    } else if first % 2.0 == 0.0 {
        size
    } else {
        size.neg()
    };
    let solid = y.lo == y.hi && y.solid && size.solid;
    if x.hi < 0.0 {
        return down.keep(solid, size.off);
    }
    // At a whole power the part above 0 is fine too, unless 0 itself has no value
    let whole = Range { lo: 0.0, ..x };
    let solid = solid && upper_power(whole, y).solid;
    range(up.lo.min(down.lo), up.hi.max(down.hi)).keep(solid, up.off && size.off)
}

// x^y for x at or above 0
fn upper_power(x: Range, y: Range) -> Range {
    if x.empty() || y.empty() || x.hi < 0.0 {
        return NOTHING;
    }
    let solid = x.lo > 0.0 || x.lo == 0.0 && (x.off || y.lo > 0.0);
    let up = Range {
        lo: x.lo.max(0.0),
        ..x
    };
    if up.lo == 0.0 && y.lo > 0.0 {
        let far = if up.hi == 0.0 {
            0.0
        } else {
            range(up.hi, up.hi).ln().mul(y).exp().hi
        };
        return range(0.0, far).keep(x.solid && y.solid && solid, x.off);
    }
    // Log misses 0^y when the exponents straddle 0.
    let mut r = up.ln().mul(y).exp();
    let zero = up.lo == 0.0 && !x.off && y.hi > 0.0;
    if zero {
        r.lo = 0.0;
        r.hi = r.hi.max(0.0);
    }
    r.keep(x.solid && y.solid && solid, !zero)
}

fn one(f: One, x: Range) -> Range {
    if x.empty() {
        return NOTHING;
    }
    let half = high(std::f64::consts::FRAC_PI_2);
    match f {
        One::Sqrt => x.sqrt(),
        One::Exp => x.exp(),
        One::Ln => x.ln(),
        One::Sin => x.sin(),
        One::Cos => x.cos(),
        One::Tan => x.tan(),
        One::ArcSin | One::ArcCos => {
            if x.lo > 1.0 || x.hi < -1.0 {
                return NOTHING;
            }
            let inside = Range {
                lo: x.lo.max(-1.0),
                hi: x.hi.min(1.0),
                solid: x.solid && x.lo >= -1.0 && x.hi <= 1.0,
                off: x.off,
            };
            let y = inside.rising(libm::asin, -half, half);
            if f == One::ArcSin {
                return y;
            }
            let top = high(std::f64::consts::PI);
            let y = range(std::f64::consts::FRAC_PI_2, half).add(y.neg());
            range(y.lo.max(0.0), y.hi.min(top)).keep(inside.solid, x.hi < 1.0)
        }
        One::ArcTan => x.rising(libm::atan, -half, half),
        One::Sinh => x.rising(libm::sinh, -INF, INF),
        One::Tanh => x.rising(libm::tanh, -1.0, 1.0),
        One::ArcSinh => x.rising(libm::asinh, -INF, INF),
        One::Erf => x.rising(libm::erf, -1.0, 1.0),
        One::ArcTanh => {
            if x.lo >= 1.0 || x.hi <= -1.0 {
                return NOTHING;
            }
            let solid = x.solid && x.lo > -1.0 && x.hi < 1.0;
            let at = |v: f64, up: bool| {
                if v <= -1.0 {
                    -INF
                } else if v >= 1.0 {
                    INF
                } else if v == 0.0 {
                    0.0
                } else if up {
                    high(high(libm::atanh(v)))
                } else {
                    low(low(libm::atanh(v)))
                }
            };
            range(at(x.lo, false), at(x.hi, true)).keep(solid, x.off)
        }
        One::Cosh => {
            let y = x.abs();
            let at = |v: f64, up: bool| {
                if v == 0.0 {
                    return 1.0;
                }
                let c = libm::cosh(v);
                if up { high(c) } else { low(c).max(1.0) }
            };
            range(
                at(y.lo, false),
                if y.hi == INF { INF } else { at(y.hi, true) },
            )
            .keep(x.solid, true)
        }
        One::Abs => x.abs(),
        One::Sign => {
            let lo = if x.lo > 0.0 || x.lo == 0.0 && x.off {
                1.0
            } else if x.lo == 0.0 {
                0.0
            } else {
                -1.0
            };
            let hi = if x.hi < 0.0 || x.hi == 0.0 && x.off {
                -1.0
            } else if x.hi == 0.0 {
                0.0
            } else {
                1.0
            };
            range(lo, hi).keep(x.solid, x.off)
        }
        One::Step => range(f64::from(x.lo >= 0.0), f64::from(x.hi >= 0.0)).keep(x.solid, false),
        One::Theta if x.lo == 0.0 && x.hi == 0.0 => NOTHING,
        One::Theta => {
            range(f64::from(x.lo >= 0.0), f64::from(x.hi > 0.0)).keep(x.solid && x.off, false)
        }
        One::Floor => range(x.lo.floor(), x.hi.floor()).keep(x.solid, false),
        One::Ceiling => range(x.lo.ceil(), x.hi.ceil()).keep(x.solid, false),
        One::Round => range(x.lo.round_ties_even(), x.hi.round_ties_even()).keep(x.solid, false),
    }
}

fn one_slope(f: One, x: Range, y: Range) -> Option<Range> {
    let unit = Range::point(1.0);
    let square = |r: Range| r.whole_power(2);
    Some(match f {
        One::Sqrt => {
            if x.lo <= 0.0 {
                return None;
            }
            y.mul(Range::point(2.0)).flip()
        }
        One::Exp => y,
        One::Ln => x.flip(),
        One::Sin => x.cos(),
        One::Cos => x.sin().neg(),
        One::Tan => unit.add(square(y)),
        One::ArcSin | One::ArcCos => {
            if x.lo <= -1.0 || x.hi >= 1.0 {
                return None;
            }
            let s = unit.add(square(x).neg()).sqrt().flip();
            if f == One::ArcSin { s } else { s.neg() }
        }
        One::ArcTan => unit.add(square(x)).flip(),
        One::Sinh => one(One::Cosh, x),
        One::Cosh => one(One::Sinh, x),
        One::Tanh => unit.add(square(y).neg()),
        One::ArcSinh => unit.add(square(x)).sqrt().flip(),
        One::ArcTanh => unit.add(square(x).neg()).flip(),
        One::Erf => square(x)
            .neg()
            .exp()
            .mul(range(FRAC_2_SQRT_PI.next_down(), FRAC_2_SQRT_PI.next_up())),
        One::Abs => {
            if x.lo >= 0.0 {
                unit
            } else if x.hi <= 0.0 {
                unit.neg()
            } else {
                range(-1.0, 1.0)
            }
        }
        One::Sign | One::Step | One::Theta | One::Floor | One::Ceiling | One::Round => {
            if y.lo != y.hi {
                return None;
            }
            Range::point(0.0)
        }
    })
}
