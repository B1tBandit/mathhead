use super::{
    expr::{negative, primes},
    real::{Big, Real, is_neg, is_zero, size},
};
use dashu::{
    base::{Abs, BitTest, Gcd},
    integer::UBig,
    rational::RBig,
};
use std::collections::BTreeMap;

// One entry per term. The key holds the power of each letter, with no zeros at the end.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Default)]
pub struct Poly(pub BTreeMap<Vec<u16>, RBig>);

fn trim(mut m: Vec<u16>) -> Vec<u16> {
    while m.last() == Some(&0) {
        m.pop();
    }
    m
}

fn times(a: &[u16], b: &[u16]) -> Vec<u16> {
    let (long, short) = if a.len() > b.len() { (a, b) } else { (b, a) };
    let mut out = long.to_vec();
    for (o, s) in out.iter_mut().zip(short) {
        *o = o.checked_add(*s).expect("a power grew too large");
    }
    out
}

fn over(a: &[u16], b: &[u16]) -> Option<Vec<u16>> {
    if b.len() > a.len() {
        return None;
    }
    let mut out = a.to_vec();
    for (o, s) in out.iter_mut().zip(b) {
        *o = o.checked_sub(*s)?;
    }
    Some(trim(out))
}

impl Poly {
    pub fn num(n: RBig) -> Poly {
        let mut p = Poly::default();
        if !n.is_zero() {
            p.0.insert(vec![], n);
        }
        p
    }

    pub fn one() -> Poly {
        Poly::num(RBig::ONE)
    }

    pub fn letter(i: usize) -> Poly {
        let mut key = vec![0; i + 1];
        key[i] = 1;
        Poly(BTreeMap::from([(key, RBig::ONE)]))
    }

    pub fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    pub fn constant(&self) -> Option<RBig> {
        match self.0.len() {
            0 => Some(RBig::ZERO),
            1 => self.0.get(&vec![]).cloned(),
            _ => None,
        }
    }

    pub fn is_one(&self) -> bool {
        self.constant().is_some_and(|n| n.is_one())
    }

    pub fn letters(&self) -> usize {
        self.0.keys().map(|k| k.len()).max().unwrap_or(0)
    }

    pub fn degree(&self, i: usize) -> usize {
        self.0
            .keys()
            .map(|k| k.get(i).copied().unwrap_or(0))
            .max()
            .unwrap_or(0) as usize
    }

    fn put(&mut self, key: Vec<u16>, n: RBig) {
        use std::collections::btree_map::Entry;
        match self.0.entry(key) {
            Entry::Vacant(v) => {
                if !n.is_zero() {
                    v.insert(n);
                }
            }
            Entry::Occupied(mut o) => {
                *o.get_mut() += n;
                if o.get().is_zero() {
                    o.remove();
                }
            }
        }
    }

    pub fn add(&self, other: &Poly) -> Poly {
        let mut out = self.clone();
        for (k, n) in &other.0 {
            out.put(k.clone(), n.clone());
        }
        out
    }

    pub fn sub(&self, other: &Poly) -> Poly {
        let mut out = self.clone();
        for (k, n) in &other.0 {
            out.put(k.clone(), -n.clone());
        }
        out
    }

    pub fn scale(&self, by: &RBig) -> Poly {
        if by.is_zero() {
            return Poly::default();
        }
        Poly(self.0.iter().map(|(k, n)| (k.clone(), n * by)).collect())
    }

    pub fn mul(&self, other: &Poly) -> Poly {
        let mut out = Poly::default();
        for (a, x) in &self.0 {
            for (b, y) in &other.0 {
                out.put(times(a, b), x * y);
            }
        }
        out
    }

    pub fn pow(&self, k: u32) -> Poly {
        let mut out = Poly::one();
        for _ in 0..k {
            out = out.mul(self);
        }
        out
    }

    pub fn lead(&self) -> (&Vec<u16>, &RBig) {
        self.0.last_key_value().unwrap()
    }

    pub fn monic(&self) -> Poly {
        if self.is_zero() {
            return self.clone();
        }
        self.scale(&(RBig::ONE / self.lead().1))
    }

    // As a polynomial in letter i, lowest power first
    pub fn coeffs(&self, i: usize) -> Vec<Poly> {
        let mut out = vec![Poly::default(); self.degree(i) + 1];
        for (k, n) in &self.0 {
            let mut key = k.clone();
            let mut d = 0;
            if i < key.len() {
                d = key[i] as usize;
                key[i] = 0;
            }
            out[d].put(trim(key), n.clone());
        }
        out
    }

    pub fn from_coeffs(i: usize, coeffs: &[Poly]) -> Poly {
        let mut out = Poly::default();
        for (d, c) in coeffs.iter().enumerate() {
            for (k, n) in &c.0 {
                let mut key = k.clone();
                if d > 0 {
                    if key.len() <= i {
                        key.resize(i + 1, 0);
                    }
                    key[i] += d as u16;
                }
                out.put(key, n.clone());
            }
        }
        out
    }

    pub fn diff(&self, i: usize) -> Poly {
        let mut out = Poly::default();
        for (k, n) in &self.0 {
            let d = k.get(i).copied().unwrap_or(0);
            if d > 0 {
                let mut key = k.clone();
                key[i] -= 1;
                out.put(trim(key), n * RBig::from(d));
            }
        }
        out
    }

    pub fn swap(&self, i: usize, to: &Poly) -> Poly {
        let mut out = Poly::default();
        for c in self.coeffs(i).iter().rev() {
            out = out.mul(to).add(c);
        }
        out
    }

    // Below, at or above 0 when letter i is this number and there are no other letters
    pub fn sign(&self, i: usize, at: &RBig) -> i32 {
        let v = self.swap(i, &Poly::num(at.clone())).constant().unwrap();
        v.cmp(&RBig::ZERO) as i32
    }

    // None if it does not divide cleanly
    pub fn divide(&self, by: &Poly) -> Option<Poly> {
        if let Some(n) = by.constant() {
            return (!n.is_zero()).then(|| self.scale(&(RBig::ONE / n)));
        }
        let (key, n) = by.lead();
        let mut rest = self.clone();
        let mut out = Poly::default();
        while !rest.is_zero() {
            let (k, m) = rest.lead();
            let step = over(k, key)?;
            let factor = m / n;
            for (b, x) in &by.0 {
                rest.put(times(b, &step), -(x * &factor));
            }
            out.put(step, factor);
        }
        Some(out)
    }

    fn content(&self, i: usize) -> Poly {
        let mut out = Poly::default();
        for c in self.coeffs(i) {
            if !c.is_zero() {
                out = gcd(&out, &c);
                if out.is_one() {
                    break;
                }
            }
        }
        out
    }

    // Whole coefficients with nothing in common, and a positive lead
    pub fn primitive(&self) -> Poly {
        self.scale(&(RBig::ONE / self.number_part()))
    }

    pub fn number_part(&self) -> RBig {
        let mut top = UBig::ZERO;
        let mut bottom = UBig::ONE;
        for n in self.0.values() {
            let t: UBig = n.numerator().clone().abs().try_into().unwrap();
            top = if top.is_zero() { t } else { top.gcd(t) };
            let d = n.denominator();
            bottom = &bottom / (&bottom).gcd(d) * d;
        }
        if top.is_zero() {
            return RBig::ONE;
        }
        let out = RBig::from_parts(top.into(), bottom);
        if negative(self.lead().1) { -out } else { out }
    }

    // This letter's factors and powers. A factor that resists is left whole.
    pub fn factor(&self) -> (RBig, Vec<(Poly, u32)>) {
        let mut out: Vec<(Poly, u32)> = vec![];
        if self.is_zero() {
            return (RBig::ZERO, out);
        }
        let number = self.number_part();
        let mut rest = self.primitive();
        for i in 0..self.letters() {
            let low = rest
                .0
                .keys()
                .map(|k| k.get(i).copied().unwrap_or(0))
                .min()
                .unwrap_or(0);
            if low > 0 {
                out.push((Poly::letter(i), low as u32));
                rest = rest.divide(&Poly::letter(i).pow(low as u32)).unwrap();
            }
        }
        let mut todo = vec![rest];
        while let Some(p) = todo.pop() {
            if p.constant().is_some() {
                continue;
            }
            let v = (0..p.letters())
                .filter(|&i| p.degree(i) > 0)
                .min_by_key(|&i| p.degree(i))
                .unwrap();
            let c = p.content(v);
            let p = p.divide(&c).unwrap();
            todo.push(c);
            for (part, power) in square_free(&p, v) {
                for f in split(&part, v) {
                    out.push((f.primitive(), power));
                }
            }
        }
        out.sort();
        // Signs and leftovers go into the number
        let mut back = Poly::one();
        for (f, k) in &out {
            back = back.mul(&f.pow(*k));
        }
        let fix = self.primitive().divide(&back).and_then(|p| p.constant());
        match fix {
            Some(n) => (number * n, out),
            None => (number, vec![(self.primitive(), 1)]),
        }
    }

    // self = outside^2 * inside. The number inside stays positive or negative as it was.
    pub fn split_square(&self) -> (Poly, Poly) {
        let (n, parts) = self.factor();
        let (mut outside, mut inside) = (Poly::one(), Poly::one());
        for (f, k) in parts {
            outside = outside.mul(&f.pow(k / 2));
            inside = inside.mul(&f.pow(k % 2));
        }
        let (mut root, mut left) = (RBig::ONE, RBig::ONE);
        let top: UBig = n.numerator().clone().abs().try_into().unwrap();
        for (side, flip) in [(top, 1isize), (n.denominator().clone(), -1)] {
            for (p, k) in primes(&side) {
                let k = k as isize * flip;
                root *= RBig::from(p.clone()).pow(k.div_euclid(2));
                left *= RBig::from(p).pow(k.rem_euclid(2));
            }
        }
        if negative(&n) {
            left = -left;
        }
        (outside.scale(&root), inside.scale(&left))
    }
}

// The remainder after scaling a by powers of b's lead
pub fn remainder(a: &[Poly], b: &[Poly]) -> Vec<Poly> {
    let mut a = a.to_vec();
    let lead = b.last().unwrap();
    while a.len() >= b.len() {
        let top = a.pop().unwrap();
        if top.is_zero() {
            continue;
        }
        let shift = a.len() + 1 - b.len();
        for x in a.iter_mut() {
            *x = x.mul(lead);
        }
        for (k, c) in b[..b.len() - 1].iter().enumerate() {
            a[shift + k] = a[shift + k].sub(&c.mul(&top));
        }
    }
    while a.last().is_some_and(|p| p.is_zero()) {
        a.pop();
    }
    a
}

pub fn gcd(a: &Poly, b: &Poly) -> Poly {
    if a.is_zero() {
        return b.primitive();
    }
    if b.is_zero() {
        return a.primitive();
    }
    if a.constant().is_some() || b.constant().is_some() {
        return Poly::one();
    }
    if a.divide(b).is_some() {
        return b.primitive();
    }
    if b.divide(a).is_some() {
        return a.primitive();
    }
    let mut main = None;
    for i in 0..a.letters().max(b.letters()) {
        let (x, y) = (a.degree(i), b.degree(i));
        if x > 0 && y == 0 {
            return gcd(&a.content(i), b);
        }
        if y > 0 && x == 0 {
            return gcd(a, &b.content(i));
        }
        if x > 0 && main.is_none_or(|(_, d)| x.max(y) < d) {
            main = Some((i, x.max(y)));
        }
    }
    let i = main.unwrap().0;
    let (ca, cb) = (a.content(i), b.content(i));
    let shared = gcd(&ca, &cb);
    let mut x = a.divide(&ca).unwrap();
    let mut y = b.divide(&cb).unwrap();
    if x.degree(i) < y.degree(i) {
        std::mem::swap(&mut x, &mut y);
    }
    if coprime(&x, &y, i) {
        return shared;
    }
    loop {
        let r = Poly::from_coeffs(i, &remainder(&x.coeffs(i), &y.coeffs(i)));
        if r.is_zero() {
            return shared.mul(&y.divide(&y.content(i)).unwrap()).primitive();
        }
        if r.degree(i) == 0 {
            return shared;
        }
        x = y;
        y = r.divide(&r.content(i)).unwrap().primitive();
    }
}

// A quick test with numbers in place of the other letters. Sharing nothing there means sharing nothing.
fn coprime(a: &Poly, b: &Poly, i: usize) -> bool {
    let (mut x, mut y) = (a.clone(), b.clone());
    for j in 0..a.letters().max(b.letters()) {
        if j != i {
            let n = Poly::num(RBig::from(17 + 13 * j as i64 + (j * j) as i64));
            x = x.swap(j, &n);
            y = y.swap(j, &n);
        }
    }
    if x.degree(i) != a.degree(i) || y.degree(i) != b.degree(i) {
        return false;
    }
    while !y.is_zero() {
        if y.degree(i) == 0 {
            return true;
        }
        let r = Poly::from_coeffs(i, &remainder(&x.coeffs(i), &y.coeffs(i)));
        x = y;
        y = if r.is_zero() { r } else { r.primitive() };
    }
    false
}

fn square_free(p: &Poly, v: usize) -> Vec<(Poly, u32)> {
    let slope = p.diff(v);
    let g = gcd(p, &slope);
    if g.is_one() {
        return vec![(p.clone(), 1)];
    }
    let mut out = vec![];
    let mut w = p.divide(&g).unwrap();
    let mut y = slope.divide(&g).unwrap();
    for power in 1.. {
        let z = y.sub(&w.diff(v));
        if z.is_zero() {
            out.push((w, power));
            break;
        }
        let a = gcd(&w, &z);
        w = w.divide(&a).unwrap();
        y = z.divide(&a).unwrap();
        if !a.is_one() {
            out.push((a, power));
        }
    }
    out.retain(|f| f.0.constant().is_none());
    out
}

fn split(p: &Poly, v: usize) -> Vec<Poly> {
    let c = p.coeffs(v);
    match c.len() - 1 {
        0 | 1 => return vec![p.clone()],
        2 => {
            // A square under the root means two plain factors
            let spread = c[1].mul(&c[1]).sub(&c[2].mul(&c[0]).scale(&4.into()));
            let (root, inside) = spread.split_square();
            if !inside.is_one() {
                return vec![p.clone()];
            }
            let line = c[2].scale(&2.into()).mul(&Poly::letter(v)).add(&c[1]);
            let one = line.add(&root);
            let one = one.divide(&one.content(v)).unwrap().primitive();
            return match p.divide(&one) {
                Some(two) => vec![one, two],
                None => vec![p.clone()],
            };
        }
        _ => {}
    }
    if c[0].is_zero() {
        let mut out = split(&p.divide(&Poly::letter(v)).unwrap(), v);
        out.push(Poly::letter(v));
        return out;
    }
    if let Some(parts) = by_roots(p, v) {
        return parts;
    }
    // Try every root whose top divides the last coefficient and whose bottom divides the first
    let tops = divisors(&c[0]);
    let bottoms = divisors(c.last().unwrap());
    if tops.len() * bottoms.len() < 3000 {
        for b in &bottoms {
            for t in &tops {
                for sign in [1i64, -1] {
                    let f = b.mul(&Poly::letter(v)).add(&t.scale(&sign.into()));
                    if let Some(rest) = p.divide(&f) {
                        let mut out = vec![f];
                        out.extend(split(&rest, v));
                        return out;
                    }
                }
            }
        }
    }
    if let Some((f, rest)) = quadratic_factor(p, v, &c) {
        let mut out = split(&f, v);
        out.extend(split(&rest, v));
        return out;
    }
    vec![p.clone()]
}

fn quadratic_factor(p: &Poly, v: usize, c: &[Poly]) -> Option<(Poly, Poly)> {
    // v^4 + a v^2 + s^2 is (v^2 + t v + s)(v^2 - t v + s) when t^2 = 2 s - a
    if c.len() == 5 && c[1].is_zero() && c[3].is_zero() && c[4].is_one() {
        let (s, rest) = c[0].split_square();
        if rest.is_one() {
            for s in [s.clone(), s.scale(&(-1).into())] {
                let (t, rest) = s.scale(&2.into()).sub(&c[2]).split_square();
                if rest.is_one() || t.is_zero() {
                    let f = Poly::from_coeffs(v, &[s, t, Poly::one()]);
                    if let Some(rest) = p.divide(&f) {
                        return Some((f, rest));
                    }
                }
            }
        }
        // Plain in v^2
        let spread = c[2].mul(&c[2]).sub(&c[0].scale(&4.into()));
        let (root, rest) = spread.split_square();
        if rest.is_one() {
            let half = RBig::from_parts(1.into(), 2u8.into());
            let f = Poly::from_coeffs(
                v,
                &[c[2].add(&root).scale(&half), Poly::default(), Poly::one()],
            );
            if let Some(rest) = p.divide(&f) {
                return Some((f, rest));
            }
        }
    }
    None
}

// Every factor of a polynomial with plain numbers and no repeats. The roots of a factor are some of its roots,
// so put them together in every way, fewest first, and keep what divides it.
// None when it is very long, or when two roots are too close together to tell apart
fn by_roots(p: &Poly, v: usize) -> Option<Vec<Poly>> {
    let mut rest = p.primitive();
    let mut c = vec![];
    for k in rest.coeffs(v) {
        c.push(k.constant()?);
    }
    if c.len() > 80 {
        return None;
    }
    // Enough for the longest number a factor can have
    let longest = c.iter().map(|n| n.numerator().bit_len()).max()?;
    let real = Real::new(longest + 2 * c.len() + 80);
    let flat = |z: &[Big; 2]| size(&z[1]) < size(&z[0]) - real.bits as isize / 2;
    let all = all_roots(&c, &real)?;
    if all.iter().filter(|z| flat(z)).count() != count_roots(&rest, v, None, None) {
        return None;
    }
    // x - r for a real root, x^2 - 2 a x + a^2 + b^2 for the pair a + b I and a - b I
    let mut groups = vec![];
    for z in &all {
        let [a, b] = z;
        if flat(z) {
            groups.push(vec![-a, real.int(1)]);
        } else if !is_neg(b) {
            groups.push(vec![a * a + b * b, -(a + a), real.int(1)]);
        }
    }
    if groups.iter().map(|g| g.len() - 1).sum::<usize>() != c.len() - 1 {
        return None;
    }
    let mut out = vec![];
    let mut degree = 1;
    let mut tries = 0;
    while 2 * degree <= rest.degree(v) {
        let mut pick = Pick {
            p: &rest,
            v,
            groups: &groups,
            real: &real,
            lead: real.num(rest.lead().1),
            chosen: vec![],
            tries,
        };
        let found = pick.factor(&real.int(0), degree);
        let chosen = pick.chosen;
        tries = pick.tries;
        let Some(f) = found else {
            degree += 1;
            continue;
        };
        for i in chosen.iter().rev() {
            groups.remove(*i);
        }
        rest = rest.divide(&f)?;
        out.push(f);
    }
    out.push(rest);
    Some(out)
}

struct Pick<'a> {
    p: &'a Poly,
    v: usize,
    groups: &'a [Vec<Big>],
    real: &'a Real,
    // Times this, every coefficient of a factor is a whole number
    lead: Big,
    chosen: Vec<usize>,
    tries: usize,
}

impl Pick<'_> {
    // A factor made of the chosen groups and later ones with this many roots more
    fn factor(&mut self, sum: &Big, left: usize) -> Option<Poly> {
        if left == 0 {
            self.tries += 1;
            // Nearly every wrong pick shows in the second coefficient
            whole(&(&self.lead * sum))?;
            return self.multiply();
        }
        for i in self.chosen.last().map_or(0, |i| i + 1)..self.groups.len() {
            let g = &self.groups[i];
            let long = g.len() - 1;
            if long > left || self.tries > 100_000 {
                continue;
            }
            self.chosen.push(i);
            let found = self.factor(&(sum + &g[long - 1]), left - long);
            if found.is_some() {
                return found;
            }
            self.chosen.pop();
        }
        None
    }

    fn multiply(&self) -> Option<Poly> {
        let mut c = vec![self.lead.clone()];
        for i in &self.chosen {
            let g = &self.groups[*i];
            let mut next = vec![self.real.int(0); c.len() + g.len() - 1];
            for (j, a) in c.iter().enumerate() {
                for (k, b) in g.iter().enumerate() {
                    next[j + k] += a * b;
                }
            }
            c = next;
        }
        let mut numbers = vec![];
        for n in &c {
            numbers.push(Poly::num(whole(n)?));
        }
        let f = Poly::from_coeffs(self.v, &numbers).primitive();
        self.p.divide(&f).is_some().then_some(f)
    }
}

fn whole(x: &Big) -> Option<RBig> {
    let near = x.round();
    (size(&(x - &near)) < -20).then(|| RBig::try_from(near).unwrap())
}

// Every root of a polynomial without repeats as [a, b] for a + b I, moved all at once until they stand still.
// The numbers come lowest power first, and the first is not 0
fn all_roots(c: &[RBig], real: &Real) -> Option<Vec<[Big; 2]>> {
    let n = c.len() - 1;
    let c: Vec<Big> = c.iter().map(|k| real.num(&(k / &c[n]))).collect();
    let mut z: Vec<[Big; 2]> = vec![];
    while z.len() < n {
        // The steepest rise from one coefficient to a later one tells how far out the roots between them lie
        let from = z.len();
        let rise = |k: usize| (size(&c[k]) - size(&c[from])) as f64 / (k - from) as f64;
        let to = (from + 1..=n).max_by(|a, b| rise(*a).total_cmp(&rise(*b)))?;
        let up = (-rise(to)).floor();
        let far = real.whole_power(&real.int(2), up as i64)? * real.float((-rise(to) - up).exp2());
        for k in from..to {
            let turn = std::f64::consts::TAU * (k - from) as f64 / (to - from) as f64;
            let (s, c) = (turn + 0.7 + from as f64).sin_cos();
            z.push([&far * real.float(c), &far * real.float(s)]);
        }
    }
    let times =
        |a: &[Big; 2], b: &[Big; 2]| [&a[0] * &b[0] - &a[1] * &b[1], &a[0] * &b[1] + &a[1] * &b[0]];
    let far = |a: &[Big; 2]| size(&a[0]).max(size(&a[1]));
    for _ in 0..300 {
        let mut still = true;
        for i in 0..n {
            let x = z[i].clone();
            let (mut f, mut d) = ([real.int(1), real.int(0)], [real.int(1), real.int(0)]);
            for k in (0..n).rev() {
                f = times(&f, &x);
                f[0] += &c[k];
            }
            for y in z[..i].iter().chain(&z[i + 1..]) {
                d = times(&d, &[&x[0] - &y[0], &x[1] - &y[1]]);
            }
            let long = &d[0] * &d[0] + &d[1] * &d[1];
            if is_zero(&long) {
                return None;
            }
            let step = times(&f, &[&d[0] / &long, -(&d[1] / &long)]);
            still &= far(&step) < far(&x) - (real.bits as isize - 40);
            z[i] = [&x[0] - &step[0], &x[1] - &step[1]];
        }
        if still {
            return Some(z);
        }
    }
    None
}

fn divisors(p: &Poly) -> Vec<Poly> {
    let (n, parts) = p.factor();
    let mut out = vec![Poly::one()];
    let top: UBig = n.numerator().clone().abs().try_into().unwrap();
    let mut grow = |f: Poly, k: u32| {
        let mut next = vec![];
        for d in &out {
            for j in 0..=k {
                next.push(d.mul(&f.pow(j)));
            }
            if next.len() > 3000 {
                break;
            }
        }
        out = next;
    };
    for (p, k) in primes(&top) {
        grow(Poly::num(p.into()), k as u32);
    }
    for (f, k) in parts {
        grow(f, k);
    }
    out
}

// Rewrite with rules that equal 0, until none of their leading terms are left
pub fn reduce(p: &Poly, rules: &[Poly]) -> Poly {
    let mut rest = p.clone();
    let mut out = Poly::default();
    'next: while !rest.is_zero() {
        let (key, n) = rest.lead();
        let (key, n) = (key.clone(), n.clone());
        for r in rules {
            let (lead, m) = r.lead();
            if let Some(step) = over(&key, lead) {
                let factor = &n / m;
                for (b, x) in &r.0 {
                    rest.put(times(b, &step), -(x * &factor));
                }
                continue 'next;
            }
        }
        rest.0.remove(&key);
        out.put(key, n);
    }
    out
}

// Complete a set of rules so that reducing gives one answer. Gives up quietly when it grows too large.
pub fn complete(rules: &[Poly]) -> Vec<Poly> {
    let mut basis: Vec<Poly> = vec![];
    for r in rules {
        if !r.is_zero() {
            basis.push(r.monic());
        }
    }
    let mut pairs = vec![];
    for i in 0..basis.len() {
        for j in 0..i {
            pairs.push((i, j));
        }
    }
    let mut steps = 0;
    while let Some((i, j)) = pairs.pop() {
        steps += 1;
        if steps > 400 || basis.len() > 40 {
            return rules.iter().map(|r| r.monic()).collect();
        }
        let (a, b) = (basis[i].lead().0.clone(), basis[j].lead().0.clone());
        let mut both = vec![0; a.len().max(b.len())];
        let mut overlap = false;
        for (k, x) in both.iter_mut().enumerate() {
            let (p, q) = (
                a.get(k).copied().unwrap_or(0),
                b.get(k).copied().unwrap_or(0),
            );
            overlap |= p > 0 && q > 0;
            *x = p.max(q);
        }
        if !overlap {
            continue;
        }
        let up = |p: &Poly, lead: &[u16]| {
            let step = over(&both, lead).unwrap();
            p.mul(&Poly(BTreeMap::from([(step, RBig::ONE)])))
        };
        let left = up(&basis[i], &a).sub(&up(&basis[j], &b));
        let r = reduce(&left, &basis);
        if !r.is_zero() {
            basis.push(r.monic());
            for k in 0..basis.len() - 1 {
                pairs.push((basis.len() - 1, k));
            }
        }
    }
    // Drop rules another one already covers
    let mut out: Vec<Poly> = vec![];
    for (i, p) in basis.iter().enumerate() {
        let covered = basis.iter().enumerate().any(|(j, q)| {
            i != j && over(p.lead().0, q.lead().0).is_some() && (q.lead().0 != p.lead().0 || j < i)
        });
        if !covered {
            out.push(p.clone());
        }
    }
    out
}

// The sign of p at a real root of m between lo and hi. m has one root there and no repeats.
pub fn sign_at(p: &Poly, m: &Poly, i: usize, lo: &RBig, hi: &RBig) -> i32 {
    if p.is_zero() {
        return 0;
    }
    if let Some(n) = p.constant() {
        return if negative(&n) { -1 } else { 1 };
    }
    let g = gcd(p, m);
    if g.degree(i) > 0 && count_roots(&g, i, Some(lo), Some(hi)) > 0 {
        return 0;
    }
    let (mut lo, mut hi) = (lo.clone(), hi.clone());
    while lo != hi && count_roots(p, i, Some(&lo), Some(&hi)) > 0 {
        halve(m, i, &mut lo, &mut hi);
    }
    p.sign(i, &hi)
}

// p has one root above lo and up to hi. Keeps the half with the root in it.
// Landing on the root itself closes the bracket
pub fn halve(p: &Poly, i: usize, lo: &mut RBig, hi: &mut RBig) {
    let top = p.sign(i, hi);
    if top == 0 {
        *lo = hi.clone();
        return;
    }
    let middle = (&*lo + &*hi) / RBig::from(2);
    let sign = p.sign(i, &middle);
    if sign != top {
        *lo = middle.clone();
    }
    if sign != -top {
        *hi = middle;
    }
}

// How many different real roots lie above lo and up to hi. No bound means all of them.
pub fn count_roots(p: &Poly, i: usize, lo: Option<&RBig>, hi: Option<&RBig>) -> usize {
    let mut chain = vec![p.clone(), p.diff(i)];
    while !chain[chain.len() - 1].is_zero() {
        let n = chain.len();
        if chain[n - 1].degree(i) == 0 {
            break;
        }
        let r = plain_remainder(&chain[n - 2], &chain[n - 1], i);
        if r.is_zero() {
            break;
        }
        let scale = RBig::ONE / RBig::from(r.number_part().numerator().clone().abs());
        chain.push(r.scale(&-scale));
    }
    let changes = |x: Option<&RBig>, up: bool| {
        let mut last = 0;
        let mut out = 0;
        for q in &chain {
            let s = match x {
                Some(x) => q.sign(i, x),
                None if q.is_zero() => 0,
                None if negative(q.lead().1) == (up || q.degree(i) % 2 == 0) => -1,
                None => 1,
            };
            if s != 0 {
                if last != 0 && s != last {
                    out += 1;
                }
                last = s;
            }
        }
        out
    };
    usize::saturating_sub(changes(lo, false), changes(hi, true))
}

fn plain_remainder(a: &Poly, b: &Poly, i: usize) -> Poly {
    let mut rest = a.clone();
    let d = b.degree(i);
    let lead = b.lead().1.clone();
    while !rest.is_zero() && rest.degree(i) >= d {
        let shift = rest.degree(i) - d;
        let n = rest.lead().1 / &lead;
        let step = Poly::letter(i).pow(shift as u32).scale(&n);
        rest = rest.sub(&b.mul(&step));
    }
    rest
}

// A real root of f, above lo and up to hi. Both are the same when the root was met exactly
#[derive(Clone, Debug)]
pub struct Root {
    pub lo: RBig,
    pub hi: RBig,
    pub f: Poly,
}

// Every real root of these polynomials, in order. No two of them may share a root.
// The brackets do not touch, so a number fits between any two roots
pub fn real_roots(all: &[Poly], i: usize) -> Vec<Root> {
    let mut parts = vec![];
    for p in all {
        if p.degree(i) > 0 {
            let once = p.divide(&gcd(p, &p.diff(i))).unwrap();
            parts.extend(split(&once, i));
        }
    }
    let mut out: Vec<Root> = vec![];
    for f in parts {
        if f.degree(i) == 1 {
            let c = f.coeffs(i);
            let x = -c[0].constant().unwrap() / c[1].constant().unwrap();
            out.push(Root {
                lo: x.clone(),
                hi: x,
                f,
            });
            continue;
        }
        let lead = f.lead().1.clone();
        let mut size = RBig::ONE;
        for n in f.0.values() {
            size += (n / &lead).abs();
        }
        let mut todo = vec![(-size.clone(), size)];
        while let Some((lo, hi)) = todo.pop() {
            match count_roots(&f, i, Some(&lo), Some(&hi)) {
                0 => {}
                1 => {
                    let (mut lo, mut hi) = (lo, hi);
                    let close = RBig::from_parts(1.into(), UBig::from(1u64 << 40));
                    while &hi - &lo > close {
                        halve(&f, i, &mut lo, &mut hi);
                    }
                    out.push(Root {
                        lo,
                        hi,
                        f: f.clone(),
                    });
                }
                _ => {
                    let middle = (&lo + &hi) / RBig::from(2);
                    todo.push((middle.clone(), hi));
                    todo.push((lo, middle));
                }
            }
        }
    }
    loop {
        out.sort_by(|a, b| (&a.lo, &a.hi).cmp(&(&b.lo, &b.hi)));
        let Some(k) = (1..out.len()).find(|&k| out[k].lo <= out[k - 1].hi) else {
            return out;
        };
        for r in &mut out[k - 1..=k] {
            halve(&r.f, i, &mut r.lo, &mut r.hi);
        }
    }
}
