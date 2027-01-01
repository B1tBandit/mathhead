use super::{
    calculus::{diff, line, numeric_sign, poly_in, waves},
    expr::{
        Call, Expr, Num, Sym, add, call, exp, expand, int, join_bases, mul, pow, raw, small, sqrt,
        sym,
    },
    fraction::{Fraction, Rows},
    gaps::patchy,
    integrate,
    name::Known,
    poly,
    real::{plain, settled},
    root,
    simplify::{Desk, Facts, Verdict, is_zero_expr, simplify, tidy},
};
use dashu::rational::RBig;
use std::collections::BTreeSet;

// Exact elimination. Each row is the coefficients and then the right side
pub fn solve_rows(mut m: Vec<Vec<Expr>>, facts: &Facts) -> Option<Vec<Expr>> {
    let n = m.first()?.len() - 1;
    let mut pivots = vec![];
    let mut row = 0;
    for c in 0..n {
        let p = (row..m.len())
            .filter(|&r| !m[r][c].is_zero())
            .min_by_key(|&r| m[r][c].size())?;
        m.swap(row, p);
        let lead = m[row][c].clone();
        for k in c..=n {
            m[row][k] = tidy(&(&m[row][k] / &lead), facts);
        }
        for r in 0..m.len() {
            if r != row && !m[r][c].is_zero() {
                let f = m[r][c].clone();
                for k in c..=n {
                    m[r][k] = tidy(&(&m[r][k] - &f * &m[row][k]), facts);
                }
            }
        }
        pivots.push(row);
        row += 1;
    }
    // Anything left over must say 0 = 0
    if m[row..].iter().any(|r| !r[n].is_zero()) {
        return None;
    }
    Some(pivots.iter().map(|&r| m[r][n].clone()).collect())
}

// The parts of a linear formula next to each unknown, and the rest
fn linear(e: &Expr, unknowns: &[Expr], facts: &Facts) -> Option<(Vec<Expr>, Expr)> {
    let mut c = vec![];
    let zeros: Vec<(Expr, Expr)> = unknowns.iter().map(|u| (u.clone(), int(0))).collect();
    let rest = e.swap_all(&zeros);
    for u in unknowns {
        let slope = tidy(&line(e, u)?, facts);
        if unknowns.iter().any(|v| slope.has(v)) {
            return None;
        }
        c.push(slope);
    }
    Some((c, rest))
}

fn derivative(k: i64, f: &Expr, at: &Expr) -> Expr {
    if k == 0 {
        call(symbol(f), vec![at.clone()])
    } else {
        raw("Derivative", vec![int(k), f.clone(), at.clone()])
    }
}

fn symbol(f: &Expr) -> &str {
    match f {
        Sym(s) => s,
        _ => "",
    }
}

fn balance(e: &Expr) -> Option<Expr> {
    e.is("Equal").then(|| &e.args()[0] - &e.args()[1])
}

// Highest derivative of f in e
fn order(e: &Expr, f: &Expr) -> i64 {
    let mut top = -1;
    if e.is("Derivative") && e.args().get(1) == Some(f) {
        top = e.args()[0].whole().unwrap_or(0);
    } else if let Call(h, args) = e
        && args.len() == 1
        && &**h == symbol(f)
    {
        top = 0;
    }
    e.args()
        .iter()
        .map(|a| order(a, f))
        .max()
        .unwrap_or(-1)
        .max(top)
}

// Differential equations in t with starting values at t = 0 or another point
pub fn dsolve(
    eqs: &[Expr],
    funcs: &[Expr],
    t: &Expr,
    facts: &Facts,
) -> Result<(Vec<Expr>, Known), String> {
    let (mut rules, mut starts) = (vec![], vec![]);
    for e in eqs {
        let b = balance(e).ok_or("Each part must be an equation with ==")?;
        if b.has(t) {
            rules.push(b);
        } else {
            starts.push(b);
        }
    }
    if rules.len() != funcs.len() {
        return Err(format!(
            "{} equations for {} unknown functions",
            rules.len(),
            funcs.len()
        ));
    }
    let orders: Vec<i64> = funcs
        .iter()
        .map(|f| rules.iter().map(|r| order(r, f)).max().unwrap())
        .collect();
    let out = laplace(&rules, &starts, funcs, &orders, t, facts)
        .or_else(|| first_order(&rules, &starts, funcs, &orders, t, facts))
        .ok_or("No exact solution found. This solves linear equations with constant coefficients, first order linear ones, and v' = a + b v + c v^2")?;
    // Put the answer back into the question, one case at a time
    if let [y] = &out[..]
        && y.is("Piecewise")
    {
        let mut known = Known::Proven("it fits the equation and every starting value");
        for c in y.args()[0].args() {
            let facts = facts.with(&c.args()[1]);
            match fits_back(&rules, &starts, funcs, &[c.args()[0].clone()], t, &facts)? {
                Known::Proven(_) => {}
                other => known = other,
            }
        }
        return Ok((out, known));
    }
    let known = fits_back(&rules, &starts, funcs, &out, t, facts)?;
    Ok((out, known))
}

fn fits_back(
    rules: &[Expr],
    starts: &[Expr],
    funcs: &[Expr],
    out: &[Expr],
    t: &Expr,
    facts: &Facts,
) -> Result<Known, String> {
    let place = |e: &Expr| {
        e.swap_with(&mut |p| {
            let (k, f, at) = if p.is("Derivative") && p.args().len() == 3 {
                (p.args()[0].whole()?, &p.args()[1], &p.args()[2])
            } else {
                let i = funcs.iter().position(|f| symbol(f) == p.head())?;
                (0, &funcs[i], &p.args()[0])
            };
            let i = funcs.iter().position(|g| g == f)?;
            let mut y = out[i].clone();
            for _ in 0..k {
                y = diff(&y, t);
            }
            Some(y.swap(t, at))
        })
    };
    let mut known = Known::Proven("it fits the equation and every starting value");
    for e in rules.iter().chain(starts) {
        match is_zero_expr(&place(e), facts) {
            Verdict::Proven => {}
            Verdict::Likely(n) => known = Known::Digits(n),
            _ => {
                return Err(
                    "The solution found did not fit the equation, so it was dropped".into(),
                );
            }
        }
    }
    Ok(known)
}

fn starting_values(
    starts: &[Expr],
    funcs: &[Expr],
    orders: &[i64],
    facts: &Facts,
) -> Option<(Expr, Vec<Vec<Expr>>)> {
    // Every start must sit at the same point. A missing one stays as a free constant
    let mut at = None;
    for s in starts {
        s.swap_with(&mut |p| {
            let hit = p.is("Derivative")
                || p.args().len() == 1 && funcs.iter().any(|f| symbol(f) == p.head());
            if hit {
                at = Some(p.args().last().unwrap().clone());
                return Some(int(0));
            }
            None
        });
    }
    let at = at.unwrap_or(int(0));
    let mut unknowns = vec![];
    for (f, n) in funcs.iter().zip(orders) {
        for k in 0..*n {
            unknowns.push(derivative(k, f, &at));
        }
    }
    let mut free = 0;
    let mut values = vec![None; unknowns.len()];
    let mut rows = vec![];
    for s in starts {
        let (mut c, rest) = linear(s, &unknowns, facts)?;
        c.push(-rest);
        rows.push(c);
    }
    // One plain value each is the usual case
    for r in &rows {
        let used: Vec<usize> = (0..unknowns.len()).filter(|&i| !r[i].is_zero()).collect();
        if let [i] = used[..] {
            values[i] = Some(tidy(&(r.last().unwrap() / &r[i]), facts));
        } else {
            return None;
        }
    }
    let mut out = vec![];
    let mut i = 0;
    for n in orders {
        let mut v = vec![];
        for _ in 0..*n {
            v.push(values[i].clone().unwrap_or_else(|| {
                free += 1;
                sym(&format!("C{free}"))
            }));
            i += 1;
        }
        out.push(v);
    }
    Some((at, out))
}

// Turn the equations into algebra in s, solve that, and turn the answer back
fn laplace(
    rules: &[Expr],
    starts: &[Expr],
    funcs: &[Expr],
    orders: &[i64],
    t: &Expr,
    facts: &Facts,
) -> Option<Vec<Expr>> {
    let (at, first) = starting_values(starts, funcs, orders, facts)?;
    let s = sym("s$");
    let mut unknowns = vec![];
    for (f, n) in funcs.iter().zip(orders) {
        for k in 0..=*n {
            unknowns.push(derivative(k, f, t));
        }
    }
    let mut rows = vec![];
    for r in rules {
        let (c, rest) = linear(r, &unknowns, facts)?;
        if c.iter().any(|c| c.has(t)) {
            return None;
        }
        let mut row = vec![];
        let mut right = -transform(&rest.swap(t, &(t + &at)), t, &s)?;
        let mut i = 0;
        for (j, n) in orders.iter().enumerate() {
            let mut sum = vec![];
            for k in 0..=*n {
                // y'' becomes s^2 Y - s y(0) - y'(0)
                sum.push(&c[i] * pow(s.clone(), int(k)));
                for m in 0..k {
                    right = right + &c[i] * pow(s.clone(), int(k - 1 - m)) * &first[j][m as usize];
                }
                i += 1;
            }
            row.push(add(sum));
        }
        row.push(right);
        rows.push(row);
    }
    let solved = solve_rows(rows, facts)?;
    let mut out = vec![];
    for y in solved {
        let rows = Rows { facts };
        let f = rows.read(&y, &s)?;
        out.push(back(&f, t, facts)?.swap(t, &(t - &at)));
    }
    Some(out.iter().map(|e| simplify(e, facts)).collect())
}

fn factorial(n: u32) -> Expr {
    call("Factorial", vec![int(n as i64)])
}

fn transform(e: &Expr, t: &Expr, s: &Expr) -> Option<Expr> {
    if e.is_zero() {
        return Some(int(0));
    }
    let mut out = vec![];
    for w in waves(e, t)? {
        if !w.quad.is_zero() {
            return None;
        }
        let u = s - &w.rate;
        let base = match &w.turn {
            None => {
                out.push(&w.c * factorial(w.n) / pow(u, int(w.n as i64 + 1)));
                continue;
            }
            Some((cos, b, phase)) => {
                let (c, d) = (
                    call("Cos", vec![phase.clone()]),
                    call("Sin", vec![phase.clone()]),
                );
                let top = if *cos { c * &u - b * d } else { d * &u + b * c };
                top / (pow(u, int(2)) + pow(b.clone(), int(2)))
            }
        };
        // Each t in front is minus one slope in s
        let mut f = base;
        for _ in 0..w.n {
            f = -diff(&f, s);
        }
        out.push(&w.c * f);
    }
    Some(add(out))
}

// From a fraction in s back to a function of t
fn back(f: &Fraction, t: &Expr, facts: &Facts) -> Option<Expr> {
    let rows = Rows { facts };
    let (whole, pieces) = rows.pieces(f)?;
    if !whole.is_empty() {
        return None;
    }
    let mut out = vec![];
    for (top, i, power) in pieces {
        let p = &f.parts[i].0;
        let k = power as i64 - 1;
        if p.len() == 2 {
            out.push(&top[0] * pow(t.clone(), int(k)) / factorial(k as u32) * exp(-&p[0] * t));
            continue;
        }
        let a = top.get(1).cloned().unwrap_or(int(0));
        let half = &p[1] / int(2);
        let b = &top[0] - &a * &half;
        let spread = tidy(&(&p[0] - &half * &half), facts);
        let grows = facts.is_negative(&spread);
        let r = sym("r$");
        let angle = &r * t;
        let fade = exp(-&half * t);
        let mut y = if grows {
            let (up, down) = (exp(angle.clone()), exp(-angle));
            fade * (&a * (&up + &down) / int(2) + b / &r * (up - down) / int(2))
        } else {
            let (cos, sin) = (call("Cos", vec![angle.clone()]), call("Sin", vec![angle]));
            fade * (&a * cos + b / &r * sin)
        };
        // Each power is a slope in the last term of the curve, which moves r^2 by as much
        for _ in 0..k {
            y = diff(&y, &r) / (int(if grows { 2 } else { -2 }) * &r);
        }
        let square = if grows { -spread } else { spread };
        let root = without_bars(&sqrt(simplify(&square, facts)));
        out.push(y.swap(&r, &root) / factorial(k as u32));
    }
    Some(add(out))
}

// r or -r, whichever has no Abs around a factor
fn without_bars(r: &Expr) -> Expr {
    let mut out = vec![];
    for f in r.factors() {
        let (base, k) = f.base_power();
        out.push(match base.is("Abs") && k.whole().is_some() {
            true => pow(base.args()[0].clone(), k),
            false => f,
        });
    }
    mul(out)
}

fn first_order(
    rules: &[Expr],
    starts: &[Expr],
    funcs: &[Expr],
    orders: &[i64],
    t: &Expr,
    facts: &Facts,
) -> Option<Vec<Expr>> {
    if rules.len() != 1 || orders[0] != 1 {
        return None;
    }
    let (at, first) = starting_values(starts, funcs, orders, facts)?;
    let start = &first[0][0];
    let (y, slope) = (derivative(0, &funcs[0], t), derivative(1, &funcs[0], t));
    let (c, rest) = linear(&rules[0], std::slice::from_ref(&slope), facts)?;
    // y' = right
    let right = tidy(&(-rest / &c[0]), facts);
    let v = sym("v$");
    let c = poly_in(&right.swap(&y, &v), &v)?;
    let get = |k: usize| c.get(k).cloned().unwrap_or(int(0));
    if c.len() <= 2 {
        // y' + p y = q, with E^(area of p) to make the left side one slope
        let (q, p) = (get(0), -get(1));
        let area = |f: &Expr| integrate::indefinite(f, t, facts).map(|a| a.0);
        let up = if p.is_zero() { int(0) } else { area(&p)? };
        let grow = exp(&up - up.swap(t, &at));
        let inside = if q.is_zero() {
            int(0)
        } else {
            let a = area(&simplify(&(&grow * q), facts))?;
            &a - a.swap(t, &at)
        };
        return Some(vec![simplify(&((start + inside) / grow), facts)]);
    }
    if c.len() == 3 && c.iter().all(|c| !c.has(t)) {
        // The sign of this decides between Tanh and Tan
        let spread = simplify(&(&c[1] * &c[1] - int(4) * &c[0] * &c[2]), facts);
        let (n, rest) = spread.split_number();
        let spread = if n > RBig::ZERO { rest } else { -rest };
        if facts.sign(&spread) == (-1, 1) {
            let mut branches = vec![];
            for when in [
                raw("Less", vec![int(0), spread.clone()]),
                raw("Less", vec![spread.clone(), int(0)]),
            ] {
                let y = first_order(rules, starts, funcs, orders, t, &facts.with(&when))?.pop()?;
                branches.push(raw("List", vec![y, when]));
            }
            // Between them both roots meet at one steady value
            let steady = -&c[1] / (int(2) * &c[2]);
            let gap = start - &steady;
            let last = &steady + &gap / (int(1) - &c[2] * &gap * (t - &at));
            return Some(vec![raw(
                "Piecewise",
                vec![raw("List", branches), simplify(&last, facts)],
            )]);
        }
        // y = -u' / (c u) turns y' = a + b y + c y^2 into u'' = b u' - a c u
        let u = sym("u$");
        let at_t = |k: i64| derivative(k, &u, t);
        let rule = at_t(2) - &c[1] * at_t(1) + &c[0] * &c[2] * at_t(0);
        let begin = [
            derivative(0, &u, &at) - int(1),
            derivative(1, &u, &at) + &c[2] * start,
        ];
        let u = laplace(&[rule], &begin, &[u], &[2], t, facts)?.pop()?;
        return Some(vec![simplify(&(-diff(&u, t) / (&c[2] * &u)), facts)]);
    }
    None
}

// c n^k r^n, one for each part of a sum
pub struct Growth {
    pub c: Expr,
    pub k: u32,
    pub r: Expr,
}

pub fn growth(e: &Expr, n: &Expr, facts: &Facts) -> Option<Vec<Growth>> {
    let mut out = vec![];
    let open = expand(&simplify_powers(e));
    for t in open.terms() {
        let (mut c, mut k, mut r) = (int(1), 0, int(1));
        for f in t.factors() {
            if !f.has(n) {
                c = c * f;
                continue;
            }
            let (b, p) = f.base_power();
            if b == *n {
                k += u32::try_from(p.whole()?).ok()?;
            } else if !b.has(n) {
                let line = poly_in(&p, n)?;
                if line.len() != 2 {
                    return None;
                }
                c = c * pow(b.clone(), line[0].clone());
                r = r * pow(b, line[1].clone());
            } else {
                return None;
            }
        }
        out.push(Growth {
            c,
            k,
            r: tidy(&r, facts),
        });
    }
    Some(out)
}

fn simplify_powers(e: &Expr) -> Expr {
    e.swap_with(&mut |p| {
        // (2 x)^n opens into 2^n x^n so each part has one base
        if p.is("Power") && p.args()[0].is("Times") && !matches!(p.args()[1], Num(_)) {
            let e = p.args()[1].clone();
            return Some(mul(p.args()[0]
                .args()
                .iter()
                .map(|b| pow(b.clone(), e.clone()))
                .collect()));
        }
        None
    })
}

// a[0] y(m) + a[1] y(m - 1) + ... = right(m) for m >= order, with y(0), y(1), ... given
pub fn recur(a: &[Expr], right: &Expr, first: &[Expr], m: &Expr, facts: &Facts) -> Option<Expr> {
    let z = sym("z$");
    let order = a.len() - 1;
    let power = |k: usize| pow(z.clone(), int(k as i64));
    // The sum of y(m) z^m is a fraction in z
    let mut top = vec![];
    if !right.is_zero() {
        for g in growth(right, m, facts)? {
            let mut f = int(1) / (int(1) - &g.r * &z);
            for _ in 0..g.k {
                f = &z * diff(&f, &z);
            }
            top.push(&g.c * f);
        }
        for i in 0..order {
            top.push(-right.swap(m, &int(i as i64)) * power(i));
        }
    }
    for (j, c) in a.iter().enumerate() {
        for i in 0..order - j {
            top.push(c * power(i + j) * &first[i]);
        }
    }
    let bottom = add(a.iter().enumerate().map(|(j, c)| c * power(j)).collect());
    let rows = Rows { facts };
    let f = rows.read(&(add(top) / bottom), &z)?;
    // Curves split into lines here, because each root is a growth rate
    let mut parts = vec![];
    let mut waves = vec![];
    for (p, k) in &f.parts {
        if p.len() == 3 {
            if let Some((r, s)) = rows.lines(p) {
                parts.push((vec![-r, int(1)], *k));
                parts.push((vec![-s, int(1)], *k));
                continue;
            }
            waves.push(parts.len());
        }
        parts.push((p.clone(), *k));
    }
    let f = Fraction { top: f.top, parts };
    let (whole, pieces) = rows.pieces(&f)?;
    if !whole.is_empty() {
        return None;
    }
    let mut out = vec![];
    for (row, i, k) in pieces {
        let p = &f.parts[i].0;
        if p.len() == 2 {
            // 1 / (z - r)^k has terms C(m + k - 1, k - 1) / (-r)^k r^-m
            let r = -&p[0];
            let rate = tidy(&(int(1) / &r), facts);
            let mut count = int(1);
            for j in 1..k as i64 {
                count = count * (m + int(j)) / int(j);
            }
            out.push(&row[0] * pow(-&rate, int(k as i64)) * expand(&count) * pow(rate, m.clone()));
            continue;
        }
        if k != 1 {
            return None;
        }
        // A pair of complex roots turns by the same angle every step
        let size = simplify(&sqrt(int(1) / &p[0]), facts);
        let cos = simplify(&(-&p[1] / (int(2) * &p[0] * &size)), facts);
        let angle = call("ArcCos", vec![cos.clone()]);
        let sin = simplify(&sqrt(int(1) - &cos * &cos), facts);
        let a = &row[0] / &p[0];
        let b = row.get(1).cloned().unwrap_or(int(0)) / &p[0];
        // 1/(1 - 2 cos g z + g^2 z^2) has terms g^m Sin[(m + 1) angle] / sin
        let turn = |k: Expr| call("Sin", vec![k * &angle]) / &sin;
        out.push(
            pow(size.clone(), m.clone()) * (a * turn(m + int(1)) + b / size * turn(m.clone())),
        );
    }
    Some(add(out))
}

// y(n) from its earlier values, or t(n) from t(n / b)
pub fn rsolve(eqs: &[Expr], func: &Expr, n: &Expr, facts: &Facts) -> Result<(Expr, Known), String> {
    let name = symbol(func);
    let (mut rule, mut starts) = (None, vec![]);
    for e in eqs {
        let b = balance(e).ok_or("Each part must be an equation with ==")?;
        if b.has(n) {
            rule = Some(b);
        } else {
            starts.push(b);
        }
    }
    let rule = rule.ok_or("No rule with the letter in it")?;
    let mut places = vec![];
    rule.swap_with(&mut |p| {
        if p.head() == name && p.args().len() == 1 {
            if !places.contains(&p.args()[0]) {
                places.push(p.args()[0].clone());
            }
            return Some(int(0));
        }
        None
    });
    let shrinks = places.iter().any(|p| p != n && (p / n).num().is_some());
    if shrinks {
        return shrinking(&rule, &starts, func, n, &places, facts);
    }
    let mut shifts = vec![];
    for p in &places {
        let k = (p - n).whole().ok_or("The steps must be whole numbers")?;
        shifts.push(k);
    }
    let top = *shifts.iter().max().ok_or("The function is missing")?;
    let low = *shifts.iter().min().unwrap();
    let order = (top - low) as usize;
    let unknowns: Vec<Expr> = (0..=order as i64)
        .map(|j| call(name, vec![n + int(top - j)]))
        .collect();
    let (a, rest) = linear(&rule, &unknowns, facts).ok_or("The rule is not linear")?;
    if a.iter().any(|c| c.has(n)) {
        return Err("Coefficients that change with the letter are not covered".into());
    }
    let mut known = vec![];
    for s in &starts {
        let mut at = None;
        s.swap_with(&mut |p| {
            if p.head() == name {
                at = Some(p.args()[0].clone());
                return Some(int(0));
            }
            None
        });
        let at = at
            .and_then(|a| a.whole())
            .ok_or("A start must be at a whole number")?;
        let u = call(name, vec![int(at)]);
        let (c, r) = linear(s, std::slice::from_ref(&u), facts).ok_or("A start is not linear")?;
        known.push((at, tidy(&(-r / &c[0]), facts)));
    }
    known.sort_by_key(|k| k.0);
    let begin = known.first().map_or(0, |k| k.0);
    let mut first = vec![];
    for i in 0..order as i64 {
        match known.iter().find(|k| k.0 == begin + i) {
            Some(k) => first.push(k.1.clone()),
            None => first.push(sym(&format!("C{}", i + 1))),
        }
    }
    let m = sym("m$");
    let right = -rest.swap(n, &(&m + int(begin - top)));
    let y = recur(&a, &right, &first, &m, facts)
        .ok_or("No exact form found. This solves linear rules with constant coefficients")?;
    let y = simplify(&expand(&y.swap(&m, &(n - int(begin)))), facts);
    // Put it back in
    let place =
        |e: &Expr| e.swap_with(&mut |p| (p.head() == name).then(|| y.swap(n, &p.args()[0])));
    let whole = facts.with(&raw("Element", vec![n.clone(), sym("Integers")]));
    let whole = whole.with(&raw(
        "LessEqual",
        vec![int(begin + order as i64), n.clone()],
    ));
    let mut how = Known::Proven("it fits the rule and every starting value");
    for e in std::iter::once(&rule).chain(&starts) {
        match is_zero_expr(&place(e), &whole) {
            Verdict::Proven => {}
            Verdict::Likely(d) => how = Known::Digits(d),
            _ => return Err("The form found did not fit the rule, so it was dropped".into()),
        }
    }
    Ok((y, how))
}

// t(n) = a t(n / b) + f(n), for n a power of b
fn shrinking(
    rule: &Expr,
    starts: &[Expr],
    func: &Expr,
    n: &Expr,
    places: &[Expr],
    facts: &Facts,
) -> Result<(Expr, Known), String> {
    let name = symbol(func);
    let mut base: Option<RBig> = None;
    for p in places {
        if let Num(r) = p / n
            && r != RBig::ONE
        {
            if base.as_ref().is_some_and(|b| *b != r) {
                return Err("Only one size of step is covered, such as n/2".into());
            }
            base = Some(r);
        }
    }
    let b = small(&(RBig::ONE / base.unwrap()))
        .filter(|b| *b > 1)
        .ok_or("The step must divide by a whole number")?;
    let unknowns = [call(name, vec![n.clone()]), call(name, vec![n / int(b)])];
    let (c, rest) = linear(rule, &unknowns, facts).ok_or("The rule is not linear")?;
    let [start] = starts else {
        return Err("Give one start, such as t[1] == 1".into());
    };
    let u = call(name, vec![int(1)]);
    let (s, r) = linear(start, std::slice::from_ref(&u), facts).ok_or("The start must be at 1")?;
    if s[0].is_zero() {
        return Err("The start must be at 1".into());
    }
    let first = -r / &s[0];
    // With n = b^k it is a plain rule in k
    let k = sym("m$");
    let grown = pow(int(b), k.clone());
    let level = |e: &Expr| tidy(&e.swap(n, &grown), facts);
    let c: Vec<Expr> = c.iter().map(level).collect();
    if c.iter().any(|c| c.has(&k)) {
        return Err("Coefficients that change with n are not covered".into());
    }
    let right = -level(&rest);
    let y = recur(&c, &right, &[first], &k, facts).ok_or("No exact form found")?;
    let y = expand(&y);
    // It has to fit the rule in k
    let gap = &c[0] * &y + &c[1] * y.swap(&k, &(&k - int(1))) - right;
    let whole = facts.with(&raw("Element", vec![k.clone(), sym("Integers")]));
    let how = match is_zero_expr(&gap, &whole) {
        Verdict::Proven => {
            Known::Proven("it fits the rule and the start for every power of the step")
        }
        Verdict::Likely(d) => Known::Digits(d),
        _ => return Err("The form found did not fit the rule, so it was dropped".into()),
    };
    // r^k is n^Log[b, r], and k is Log[b, n]
    let log = |e: Expr| call("Log", vec![e]);
    let out = y.swap_with(&mut |p| {
        if p == &k {
            return Some(log(n.clone()) / log(int(b)));
        }
        if p.is("Power") && p.args()[1].has(&k) {
            let rate = &p.args()[1] / &k;
            if rate.has(&k) {
                return None;
            }
            let base = p.args()[0].clone();
            if base == int(b) {
                return Some(pow(n.clone(), rate));
            }
            // A negative rate can have a whole power here, but it has no real logarithm.
            if !facts.is_positive(&base) {
                return None;
            }
            return Some(pow(n.clone(), rate * log(base) / log(int(b))));
        }
        None
    });
    let positive = facts.with(&raw("Less", vec![int(0), n.clone()]));
    Ok((simplify(&out, &positive), how))
}

// Roots of one polynomial, or the solution of linear equations
pub fn solve(eqs: &[Expr], unknowns: &[Expr], facts: &Facts) -> Result<Vec<Vec<Expr>>, String> {
    let mut all = vec![];
    for e in eqs {
        // Find candidates on the cancelled form. The caller checks the original domains.
        let gap = balance(e).ok_or("Each part must be an equation with ==")?;
        all.push(gap.swap_with(&mut |_| None));
    }
    if all.len() == unknowns.len() || all.len() > unknowns.len() {
        let mut rows = vec![];
        for e in &all {
            if let Some((mut c, rest)) = linear(e, unknowns, facts) {
                c.push(-rest);
                rows.push(c);
            }
        }
        if rows.len() == all.len() {
            let out = solve_rows(rows, facts).ok_or("No single solution")?;
            return Ok(vec![out.iter().map(|e| simplify(e, facts)).collect()]);
        }
    }
    if let ([e], [x]) = (&all[..], unknowns) {
        return Ok(roots_of(e, x, facts)?
            .into_iter()
            .map(|r| vec![r])
            .collect());
    }
    // Use one equation to remove one unknown, then go on with the rest
    for (i, e) in all.iter().enumerate() {
        for (j, u) in unknowns.iter().enumerate() {
            let Some((c, rest)) = linear(e, std::slice::from_ref(u), facts) else {
                continue;
            };
            if c[0].is_zero() || unknowns.iter().any(|v| c[0].has(v)) {
                continue;
            }
            let value = simplify(&(-rest / &c[0]), facts);
            let mut others = all.clone();
            others.remove(i);
            let others: Vec<Expr> = others
                .iter()
                .map(|o| raw("Equal", vec![simplify(&o.swap(u, &value), facts), int(0)]))
                .collect();
            let mut names = unknowns.to_vec();
            names.remove(j);
            let mut out = vec![];
            for mut found in solve(&others, &names, facts)? {
                let pairs: Vec<(Expr, Expr)> = names.iter().cloned().zip(found.clone()).collect();
                found.insert(j, simplify(&value.swap_all(&pairs), facts));
                out.push(found);
            }
            return Ok(out);
        }
    }
    // Differences of circles and spheres are plain lines
    for i in 0..all.len() {
        for j in 0..i {
            let gap = tidy(&(&all[i] - &all[j]), facts);
            if gap.size() < all[i].size() && linear(&gap, unknowns, facts).is_some() {
                let mut new = all.clone();
                new[i] = gap;
                let new: Vec<Expr> = new
                    .iter()
                    .map(|e| raw("Equal", vec![e.clone(), int(0)]))
                    .collect();
                return solve(&new, unknowns, facts);
            }
        }
    }
    if all.len() < unknowns.len() {
        return Err("There are more letters than equations, so the solutions have no end".into());
    }
    by_elimination(&all, unknowns, facts)
}

// Polynomials with plain numbers: rules that remove one letter after the other
fn by_elimination(
    all: &[Expr],
    unknowns: &[Expr],
    facts: &Facts,
) -> Result<Vec<Vec<Expr>>, String> {
    let not_covered = "These equations are not covered. Linear ones, polynomials with plain numbers and ones that reduce to a single letter are";
    let desk = Desk::new(&all.iter().collect::<Vec<_>>(), facts);
    let names = desk.letter_list();
    if names.len() != unknowns.len() || names.iter().any(|l| !unknowns.contains(l)) {
        return Err(not_covered.into());
    }
    let mut tops = vec![];
    for e in all {
        tops.push(desk.read(e).ok_or(not_covered)?.top);
    }
    let rules: Vec<Expr> = poly::complete(&tops)
        .iter()
        .map(|p| desk.write(p))
        .collect();
    let mut out = vec![];
    for found in fill_in(&rules, names, facts)? {
        let place = |u: &Expr| found[names.iter().position(|n| n == u).unwrap()].clone();
        out.push(unknowns.iter().map(place).collect());
    }
    Ok(out)
}

// Solve for the last letter, put each value in, and go on with the letters before it
fn fill_in(rules: &[Expr], names: &[Expr], facts: &Facts) -> Result<Vec<Vec<Expr>>, String> {
    let Some((last, others)) = names.split_last() else {
        return Ok(vec![vec![]]);
    };
    let alone = rules
        .iter()
        .filter(|e| e.has(last) && !others.iter().any(|o| e.has(o)))
        .min_by_key(|e| poly_in(e, last).map_or(99, |c| c.len()));
    let alone = alone.ok_or("The solutions have no end, or there are too many to work out here")?;
    let mut out = vec![];
    for r in roots_of(alone, last, facts)? {
        let mut left = vec![];
        let mut fits = true;
        for e in rules {
            let e = tidy(&e.swap(last, &r), facts);
            if !e.letters().is_empty() {
                left.push(e);
            } else if numeric_sign(&e) != Some(0) {
                fits = false;
            }
        }
        if !fits {
            continue;
        }
        for mut found in fill_in(&left, others, facts)? {
            found.push(r.clone());
            out.push(found);
        }
    }
    Ok(out)
}

pub fn roots_of(e: &Expr, x: &Expr, facts: &Facts) -> Result<Vec<Expr>, String> {
    if let Some((slope, rest)) = linear(e, std::slice::from_ref(x), facts)
        && slope[0].num().is_some_and(|n| !n.is_zero())
    {
        return Ok(vec![simplify(&(-rest / &slope[0]), facts)]);
    }
    // (1 + x/12)^60 == 2 is undone from the outside in. Multiplied out it would have 61 terms
    let (bound, free): (Vec<Expr>, Vec<Expr>) = e.terms().into_iter().partition(|t| t.has(x));
    if let [t] = &bound[..]
        && let (c, power) = t.split_letter(x)
        && power.is("Power")
        && power.args()[0] != *x
        && power.args()[1].whole().is_some()
        && let Ok(found) = undo(&power, &simplify(&(-add(free) / c), facts), x, facts)
    {
        return Ok(found);
    }
    let rows = Rows { facts };
    let Some(f) = rows.read(&(int(1) / e), x) else {
        // With plain numbers alone, every real root can be named
        let desk = Desk::new(&[e], facts);
        if let [only] = desk.letter_list()
            && only == x
            && let Some(f) = desk.read(e)
        {
            return root::named(&f.top, 0)
                .ok_or("Two roots are too close together to tell apart".into());
        }
        return by_part(e, x, desk.letter_list(), facts);
    };
    let mut out = vec![];
    for (p, _) in &f.parts {
        if p.len() == 2 {
            out.push(simplify(&-&p[0], facts));
            continue;
        }
        let spread = tidy(&(&p[1] * &p[1] - int(4) * &p[0]), facts);
        if facts.is_negative(&spread) {
            continue;
        }
        let root = sqrt(spread);
        for sign in [-1, 1] {
            out.push(simplify(&((int(sign) * &root - &p[1]) / int(2)), facts));
        }
    }
    Ok(out)
}

// An equation in one part, such as E^x or Sqrt[x + 1]: solve for that part, then for x
fn by_part(e: &Expr, x: &Expr, letters: &[Expr], facts: &Facts) -> Result<Vec<Expr>, String> {
    // 10^x is kept as 2^x 5^x. With a letter for the 10 it is one part again
    let ten = sym("base$");
    let mut bases = vec![];
    let whole = e.swap_with(&mut |p| {
        let old = p.factors();
        let mut new = join_bases(old.clone());
        if !p.is("Times") || new.len() == old.len() {
            return None;
        }
        for f in new.iter_mut().filter(|f| f.has(x) && !old.contains(f)) {
            let (b, k) = f.base_power();
            bases.push(b);
            *f = pow(ten.clone(), k);
        }
        Some(mul(new))
    });
    if let Some(b) = bases.first()
        && bases.iter().all(|other| other == b)
    {
        let facts = facts.with(&raw("Less", vec![int(1), ten.clone()]));
        let found = roots_of(&whole, x, &facts)?;
        return Ok(found
            .iter()
            .map(|r| simplify(&r.swap(&ten, b), &facts))
            .collect());
    }
    let mut parts = BTreeSet::new();
    integrate::inner_parts(e, x, &mut parts);
    parts.extend(letters.iter().filter(|l| l.has(x) && *l != x).cloned());
    let mut parts: Vec<Expr> = parts
        .into_iter()
        .filter(|p| !p.is("Plus") && !p.is("Times"))
        .collect();
    parts.sort_by_key(|p| std::cmp::Reverse(p.size()));
    let mut why = "The equation does not come down to one part with x in it".to_string();
    for part in &parts {
        let u = sym(&format!("part{}$", part.size()));
        let mut new = integrate::swap_power(e, part, &u);
        let mixed = new.has(x);
        // With u = (a x + b)^(1/q), the x left over is (u^q - b)/a
        if mixed
            && let (b, Num(k)) = part.base_power()
            && !k.is_int()
            && k.numerator() == &1.into()
            && let Some(line) = poly_in(&b, x)
            && line.len() == 2
        {
            let q = Num(RBig::ONE / k);
            new = new.swap(x, &((pow(u.clone(), q) - &line[0]) / &line[1]));
        }
        if new.has(x) || new.undefined() {
            continue;
        }
        let found = roots_of(&new, &u, facts).and_then(|all| {
            let mut out: Vec<Expr> = vec![];
            for r in all {
                for v in undo(part, &r, x, facts)? {
                    let same = out
                        .iter()
                        .any(|o| *o == v || numeric_sign(&(o - &v)) == Some(0));
                    let fits =
                        !mixed || !matches!(is_zero_expr(&e.swap(x, &v), facts), Verdict::False(_));
                    if !same && fits {
                        out.push(v);
                    }
                }
            }
            Ok(out)
        });
        match found {
            Ok(out) => return Ok(out),
            Err(e) => why = e,
        }
    }
    Err(why)
}

// Every x with part == r, where part is one function of a formula in x
fn undo(part: &Expr, r: &Expr, x: &Expr, facts: &Facts) -> Result<Vec<Expr>, String> {
    let sign = |e: Expr| {
        // Abs[a] shows its sign once it is a
        let e = simplify(&e, facts);
        match facts.sign(&e) {
            (0, 0) => Ok(0),
            (1, _) => Ok(1),
            (_, -1) => Ok(-1),
            _ => Err(format!(
                "It depends on whether {e} is above 0. Say so with Assumptions"
            )),
        }
    };
    // Enough where 0 itself makes no difference
    let least = |e: Expr| match facts.sign(&simplify(&e, facts)) {
        (0.., _) => Ok(true),
        _ => sign(e).map(|s| s >= 0),
    };
    let args = part.args();
    let inner = &args[0];
    let one = |h: &str| call(h, vec![r.clone()]);
    let half = sym("Pi") / int(2);
    let to: Vec<Expr> = match part.head() {
        "Power" if !inner.has(x) => {
            if let Some(why) = patchy(part, &|p| facts.is_negative(&p.args()[0])) {
                return Err(why);
            }
            if sign(r.clone())? <= 0 {
                return Ok(vec![]);
            }
            let power = one("Log") / call("Log", vec![inner.clone()]);
            return roots_of(&(&args[1] - simplify(&power, facts)), x, facts);
        }
        "Power" if !args[1].has(x) => {
            let k = &args[1];
            let back = int(1) / k;
            let s = match facts.sign(&simplify(r, facts)) {
                (0, 1) if facts.is_positive(k) => 1,
                _ => sign(r.clone())?,
            };
            match k.whole() {
                _ if s == 0 => {
                    if sign(k.clone())? > 0 {
                        vec![int(0)]
                    } else {
                        vec![]
                    }
                }
                Some(k) if k % 2 != 0 && s < 0 => vec![-pow(-r, back)],
                _ if s < 0 => vec![],
                Some(k) if k % 2 == 0 => vec![-pow(r.clone(), back.clone()), pow(r.clone(), back)],
                _ => vec![pow(r.clone(), back)],
            }
        }
        "Log" => vec![exp(r.clone())],
        "Sinh" => vec![one("ArcSinh")],
        "ArcSinh" => vec![one("Sinh")],
        "ArcTanh" => vec![one("Tanh")],
        "Abs" => match r {
            r if r.is_zero() => vec![int(0)],
            r if least(r.clone())? => vec![-r, r.clone()],
            _ => vec![],
        },
        "ArcCosh" => {
            if least(r.clone())? {
                vec![one("Cosh")]
            } else {
                vec![]
            }
        }
        "Cosh" => match r - int(1) {
            gap if gap.is_zero() => vec![int(0)],
            gap if least(gap.clone())? => vec![-one("ArcCosh"), one("ArcCosh")],
            _ => vec![],
        },
        "Tanh" => {
            if sign(int(1) - one("Abs"))? > 0 {
                vec![one("ArcTanh")]
            } else {
                vec![]
            }
        }
        "ArcTan" if args.len() == 1 => {
            if sign(half - one("Abs"))? > 0 {
                vec![one("Tan")]
            } else {
                vec![]
            }
        }
        "ArcSin" => {
            if least(half - one("Abs"))? {
                vec![one("Sin")]
            } else {
                vec![]
            }
        }
        "ArcCos" => {
            let inside = least(r.clone())? && least(sym("Pi") - r)?;
            if inside { vec![one("Cos")] } else { vec![] }
        }
        "Sin" | "Cos" | "Tan" => {
            let bases = match part.head() {
                "Tan" => vec![one("ArcTan")],
                _ if !least(int(1) - one("Abs"))? => return Ok(vec![]),
                "Sin" => vec![one("ArcSin"), sym("Pi") - one("ArcSin")],
                _ => vec![one("ArcCos"), -one("ArcCos")],
            };
            return turns(inner, &bases, if part.is("Tan") { 1 } else { 2 }, x, facts);
        }
        h => return Err(format!("{h} cannot be undone here")),
    };
    let mut out = vec![];
    for v in to {
        out.extend(roots_of(&(inner - v), x, facts)?);
    }
    Ok(out)
}

// Every x between its limits where angle is one of the bases plus whole turns
fn turns(
    angle: &Expr,
    bases: &[Expr],
    half_turns: i64,
    x: &Expr,
    facts: &Facts,
) -> Result<Vec<Expr>, String> {
    let ends =
        format!("The solutions repeat without end. Add plain limits, such as 0 <= {x} <= Pi");
    let line = poly_in(angle, x)
        .filter(|c| c.len() == 2)
        .ok_or_else(|| ends.clone())?;
    let number = |e: &Expr| settled(e, &Default::default(), 30).map(|v| plain(&v));
    let (mut lo, mut hi) = (f64::NEG_INFINITY, f64::INFINITY);
    for (e, _) in &facts.above {
        if let Some(c) = poly_in(e, x).filter(|c| c.len() == 2)
            && let (Some(edge), Some(slope)) = (number(&(-&c[0] / &c[1])), number(&c[1]))
        {
            if slope > 0.0 {
                lo = lo.max(edge)
            } else {
                hi = hi.min(edge)
            }
        }
    }
    let step = int(half_turns) * sym("Pi") / &line[1];
    let wide = number(&step).ok_or_else(|| ends.clone())?;
    if !(hi - lo).is_finite() || (hi - lo) / wide.abs() > 1000.0 {
        return Err(ends);
    }
    let mut out: Vec<Expr> = vec![];
    for b in bases {
        let first = simplify(&((b - &line[0]) / &line[1]), facts);
        let fits = |from: f64| {
            let (p, q) = ((lo - from) / wide, (hi - from) / wide);
            (
                (p.min(q) - 1e-9).ceil() as i64,
                (p.max(q) + 1e-9).floor() as i64,
            )
        };
        let mut span = number(&first).map(fits);
        if span.is_none() {
            // With letters in it, the same turns must fit wherever the letters are
            for seed in 1..=12 {
                let at = facts
                    .sample(&first.letters(), seed)
                    .ok_or_else(|| ends.clone())?;
                let from = settled(&first, &at, 30).ok_or_else(|| ends.clone())?;
                let now = fits(plain(&from));
                if *span.get_or_insert(now) != now {
                    return Err("Which solutions lie between the limits depends on the other letters. Give those numbers, or tighter limits".into());
                }
            }
        }
        let (from, to) = span.unwrap();
        for k in from..=to {
            let v = simplify(&(&first + int(k) * &step), facts);
            if !out.iter().any(|o| numeric_sign(&(o - &v)) == Some(0)) {
                out.push(v);
            }
        }
    }
    Ok(out)
}
