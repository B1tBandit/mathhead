use super::{
    expr::{Expr, Num, add, int, negative, pow, ratio, raw, sqrt},
    poly::{self, Poly, Root, halve, real_roots},
    real::{Big, Point, Real, is_neg, is_zero, settled, size},
    simplify::{Facts, simplify},
};
use dashu::rational::RBig;

// Every real root of a polynomial with plain numbers, in order.
// Short ones are written out. The rest are Root[p &, k], the k-th real root, as Wolfram writes them
pub fn named(p: &Poly, i: usize) -> Option<Vec<Expr>> {
    let mut out = vec![];
    for (f, _) in p.factor().1 {
        let c: Vec<RBig> = f.coeffs(i).iter().map(|c| c.constant().unwrap()).collect();
        if c.len() < 2 {
            continue;
        }
        // x^6 - 10 x^3 + 1 is a quadratic in x^3
        let mut step = 0;
        for (k, n) in c.iter().enumerate().skip(1) {
            if !n.is_zero() {
                step = gcd(step, k);
            }
        }
        let inner: Vec<RBig> = c.iter().step_by(step).cloned().collect();
        if inner.len() <= 3 {
            for y in short_roots(&inner) {
                let up = !is_neg(&settled(&y, &Point::new(), 20)?);
                let part = ratio(1, step as i64);
                if step == 1 {
                    out.push(y);
                } else if step % 2 == 1 {
                    out.push(if up { pow(y, part) } else { -pow(-y, part) });
                } else if up {
                    out.push(-pow(y.clone(), part.clone()));
                    out.push(pow(y, part));
                }
            }
            continue;
        }
        for k in 1..=real_roots(&[f], i).len() {
            out.push(raw(
                "Root",
                vec![raw("Function", vec![body(&c)]), int(k as i64)],
            ));
        }
    }
    let mut placed: Vec<(Big, Expr)> = vec![];
    for e in out {
        placed.push((settled(&e, &Point::new(), 300)?, e));
    }
    placed.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
    // Roots this close together cannot be put in order
    for pair in placed.windows(2) {
        let (a, b) = (&pair[0].0, &pair[1].0);
        if size(&(b - a)) < size(a).max(size(b)) - 250 {
            return None;
        }
    }
    Some(placed.into_iter().map(|p| p.1).collect())
}

fn gcd(a: usize, b: usize) -> usize {
    if b == 0 { a } else { gcd(b, a % b) }
}

fn short_roots(c: &[RBig]) -> Vec<Expr> {
    if c.len() == 2 {
        return vec![Num(-&c[0] / &c[1])];
    }
    let spread = &c[1] * &c[1] - RBig::from(4) * &c[0] * &c[2];
    if negative(&spread) {
        return vec![];
    }
    let mut out = vec![];
    for sign in [-1, 1] {
        let top = int(sign) * sqrt(Num(spread.clone())) - Num(c[1].clone());
        out.push(simplify(
            &(top / Num(RBig::from(2) * &c[2])),
            &Facts::default(),
        ));
    }
    out
}

fn body(c: &[RBig]) -> Expr {
    let slot = raw("Slot", vec![int(1)]);
    add(c
        .iter()
        .enumerate()
        .map(|(k, n)| Num(n.clone()) * pow(slot.clone(), int(k as i64)))
        .collect())
}

// The k-th real root of the function's polynomial
pub fn value(function: &Expr, k: i64, bits: usize) -> Option<Big> {
    let body = function.args().first()?;
    let slot = raw("Slot", vec![int(1)]);
    let mut c = vec![];
    for e in super::calculus::poly_in(body, &slot)? {
        c.push(Poly::num(e.num()?.clone()));
    }
    let p = Poly::from_coeffs(0, &c);
    let p = p.divide(&poly::gcd(&p, &p.diff(0)))?;
    let all = real_roots(std::slice::from_ref(&p), 0);
    let Root { mut lo, mut hi, .. } = all.get(usize::try_from(k - 1).ok()?)?.clone();
    let real = Real::new(bits + 40);
    loop {
        let middle = real.num(&((&lo + &hi) / RBig::from(2)));
        let gap = real.num(&(&hi - &lo));
        if lo == hi || size(&gap) < size(&middle) - bits as isize {
            return Some(middle);
        }
        // Steps from a wide bracket can run off to another root
        if let Some(x) = polish(&p, middle, &real, bits)
            && x >= real.num(&lo)
            && x <= real.num(&hi)
        {
            return Some(x);
        }
        for _ in 0..40 {
            halve(&p, 0, &mut lo, &mut hi);
        }
    }
}

// Newton's steps from x until they stop moving it
fn polish(p: &Poly, mut x: Big, real: &Real, bits: usize) -> Option<Big> {
    let horner = |p: &Poly, x: &Big| {
        let mut out = real.int(0);
        for n in p.coeffs(0).iter().rev() {
            out = out * x + real.num(&n.constant().unwrap());
        }
        out
    };
    let slope = p.diff(0);
    for _ in 0..60 {
        let down = horner(&slope, &x);
        if is_zero(&down) {
            return None;
        }
        let step = horner(p, &x) / down;
        let done = size(&step) < size(&x) - bits as isize;
        x -= step;
        if done || is_zero(&x) {
            return Some(x);
        }
    }
    None
}
