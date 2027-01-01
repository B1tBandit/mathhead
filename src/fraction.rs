use super::{
    calculus::numeric_sign,
    expr::{Expr, add, int, mul, pow, ratio, sqrt},
    simplify::{Desk, Facts, tidy},
};

// A polynomial in one letter, lowest power first. The coefficients are formulas without that letter.
pub type Row = Vec<Expr>;

// One top, the number of the factor under it, and that factor's power
pub type Piece = (Row, usize, u32);

pub struct Fraction {
    pub top: Row,
    // Each factor of the bottom starts with 1 at its highest power
    pub parts: Vec<(Row, u32)>,
}

pub fn write(row: &Row, x: &Expr) -> Expr {
    add(row
        .iter()
        .enumerate()
        .map(|(k, c)| c * pow(x.clone(), int(k as i64)))
        .collect())
}

fn trim(mut r: Row) -> Row {
    while r.last().is_some_and(|c| c.is_zero()) {
        r.pop();
    }
    r
}

// Does arithmetic on rows under one set of facts
pub struct Rows<'a> {
    pub facts: &'a Facts,
}

impl Rows<'_> {
    fn tidy(&self, e: Expr) -> Expr {
        let t = tidy(&e, self.facts);
        // Roots of roots can hide a zero
        if !t.is_zero()
            && t.letters().is_empty()
            && t.has_head(&["Power"])
            && numeric_sign(&t) == Some(0)
        {
            return int(0);
        }
        t
    }

    pub fn times(&self, a: &Row, b: &Row) -> Row {
        if a.is_empty() || b.is_empty() {
            return vec![];
        }
        let mut out = vec![vec![]; a.len() + b.len() - 1];
        for (i, x) in a.iter().enumerate() {
            for (j, y) in b.iter().enumerate() {
                out[i + j].push(x * y);
            }
        }
        trim(out.into_iter().map(|t| self.tidy(add(t))).collect())
    }

    pub fn minus(&self, a: &Row, b: &Row) -> Row {
        let mut out = a.clone();
        out.resize(a.len().max(b.len()), int(0));
        for (i, y) in b.iter().enumerate() {
            out[i] = self.tidy(&out[i] - y);
        }
        trim(out)
    }

    pub fn divide(&self, a: &Row, b: &Row) -> (Row, Row) {
        let mut rest = a.clone();
        let mut out = vec![int(0); (a.len() + 1).saturating_sub(b.len())];
        let lead = b.last().unwrap();
        while rest.len() >= b.len() {
            let shift = rest.len() - b.len();
            let n = self.tidy(rest.last().unwrap() / lead);
            for (i, y) in b.iter().enumerate().take(b.len() - 1) {
                rest[shift + i] = self.tidy(&rest[shift + i] - &n * y);
            }
            rest.pop();
            rest = trim(rest);
            out[shift] = n;
        }
        (trim(out), rest)
    }

    // The row that gives 1 when multiplied by a, up to multiples of m
    fn inverse(&self, a: &Row, m: &Row) -> Option<Row> {
        let (mut r0, mut r1) = (m.clone(), self.divide(a, m).1);
        let (mut s0, mut s1): (Row, Row) = (vec![], vec![int(1)]);
        while r1.len() > 1 {
            let (q, r) = self.divide(&r0, &r1);
            let s = self.minus(&s0, &self.times(&q, &s1));
            (r0, r1) = (r1, r);
            (s0, s1) = (s1, s);
        }
        let n = r1.first()?.clone();
        Some(s1.iter().map(|c| self.tidy(c / &n)).collect())
    }

    // Partial fractions. Gives the whole part and then the pieces
    pub fn pieces(&self, f: &Fraction) -> Option<(Row, Vec<Piece>)> {
        let mut bottom = vec![int(1)];
        let mut powers = vec![];
        for (p, k) in &f.parts {
            let mut full = vec![int(1)];
            for _ in 0..*k {
                full = self.times(&full, p);
            }
            bottom = self.times(&bottom, &full);
            powers.push(full);
        }
        let (whole, rest) = self.divide(&f.top, &bottom);
        let mut out = vec![];
        for (i, full) in powers.iter().enumerate() {
            let others = self.divide(&bottom, full).0;
            let flip = self.inverse(&others, full)?;
            let mut part = self.divide(&self.times(&rest, &flip), full).1;
            // Write it in powers of the factor itself
            let (p, k) = &f.parts[i];
            for power in (1..=*k).rev() {
                let (q, r) = self.divide(&part, p);
                if !r.is_empty() {
                    out.push((r, i, power));
                }
                part = q;
            }
        }
        Some((whole, out))
    }

    // Reads e as a fraction in x and splits the bottom into lines and curves of degree 2
    pub fn read(&self, e: &Expr, x: &Expr) -> Option<Fraction> {
        let desk = Desk::new(&[e], self.facts);
        let f = desk.read(e)?;
        if desk.letter_list().iter().any(|l| l != x && l.has(x)) {
            return None;
        }
        let Some(i) = desk.position(x) else {
            return Some(Fraction {
                top: vec![desk.write_frac(&f, false)],
                parts: vec![],
            });
        };
        let row =
            |p: &super::poly::Poly| -> Row { p.coeffs(i).iter().map(|c| desk.write(c)).collect() };
        let (n, factors) = f.bottom.factor();
        let mut front = vec![Expr::Num(n)];
        let mut parts = vec![];
        for (p, k) in factors {
            let r = row(&p);
            if r.len() == 1 {
                front.push(pow(r[0].clone(), int(k as i64)));
                continue;
            }
            let lead = r.last().unwrap().clone();
            front.push(pow(lead.clone(), int(k as i64)));
            let r: Row = r.iter().map(|c| self.tidy(c / &lead)).collect();
            for q in self.open(r)? {
                parts.push((q, k));
            }
        }
        let front = mul(front);
        Some(Fraction {
            top: trim(row(&f.top).iter().map(|c| self.tidy(c / &front)).collect()),
            parts,
        })
    }

    // Splits further with square roots where plain numbers are not enough
    fn open(&self, r: Row) -> Option<Vec<Row>> {
        if r.len() <= 3 {
            return Some(vec![r]);
        }
        if r.len() == 5 && r[1].is_zero() && r[3].is_zero() {
            let (p, q) = (&r[2], &r[0]);
            let spread = self.tidy(p * p - int(4) * q);
            return match self.facts.sign(&spread) {
                (0.., _) => {
                    let root = sqrt(spread);
                    let half = ratio(1, 2);
                    Some(vec![
                        vec![self.tidy(&half * (p + &root)), int(0), int(1)],
                        vec![self.tidy(&half * (p - &root)), int(0), int(1)],
                    ])
                }
                (_, -1) => {
                    let s = self.tidy(sqrt(q.clone()));
                    let t = self.tidy(sqrt(int(2) * &s - p));
                    Some(vec![
                        vec![s.clone(), t.clone(), int(1)],
                        vec![s, -t, int(1)],
                    ])
                }
                _ => None,
            };
        }
        None
    }

    // Splits x^2 + p x + q into two lines. None when the roots are not real or not known to be
    pub fn lines(&self, r: &Row) -> Option<(Expr, Expr)> {
        let spread = self.tidy(&r[1] * &r[1] - int(4) * &r[0]);
        if self.facts.sign(&spread).0 < 0 {
            return None;
        }
        let root = self.tidy(sqrt(spread));
        let half = ratio(1, 2);
        Some((
            self.tidy(&half * (&root - &r[1])),
            self.tidy(-&half * (&root + &r[1])),
        ))
    }
}
