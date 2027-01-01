use super::{
    calculus::poly_in,
    expr::{Expr, Num, Sym, add, call, exp, expand, int, mul, pow, ratio, raw, sym},
    fraction::Rows,
    name::{self, Known},
    real::{Big, Point, Real, is_zero, plain, settled, size},
    simplify::{Desk, Facts, Verdict, is_zero_expr, simplify, tidy},
    solve::{growth, recur, solve_rows},
};
use dashu::{base::Abs, rational::RBig};

// The sum of f from lo to hi. hi may be Infinity
pub fn sum(
    f: &Expr,
    k: &Expr,
    lo: &Expr,
    hi: &Expr,
    facts: &Facts,
) -> Result<(Expr, Known), String> {
    if let (Some(a), Some(b)) = (lo.whole(), hi.whole())
        && b - a < 5000
    {
        let mut out = vec![];
        for i in a..=b {
            out.push(f.swap(k, &int(i)));
        }
        return Ok((
            simplify(&add(out), facts),
            Known::Proven("every term was added"),
        ));
    }
    let m = sym("m$");
    let whole = facts.with(&raw("Element", vec![k.clone(), sym("Integers")]));
    let whole = whole.with(&raw("Element", vec![m.clone(), sym("Integers")]));
    // The running total grows by one term each step
    let moved = f.swap(k, &(&m + lo));
    let start = moved.swap(&m, &int(0));
    let total = recur(&[int(1), int(-1)], &moved, &[start], &m, &whole);
    if let Some(y) = total {
        let gap = &y - y.swap(&m, &(&m - int(1))) - &moved;
        let how = match is_zero_expr(&gap, &whole) {
            Verdict::Proven => Known::Proven("the total grows by exactly one term each step"),
            Verdict::Likely(d) => Known::Digits(d),
            _ => return Err("The total found did not fit, so it was dropped".into()),
        };
        if !hi.infinite() {
            let y = add(y
                .terms()
                .into_iter()
                .map(|t| join_rates(t, &m, facts))
                .collect());
            let e = expand(&y.swap(&m, &(hi - lo)));
            return Ok((simplify(&e, facts), how));
        }
        let mut out = vec![];
        for g in growth(&y, &m, facts).ok_or("No limit found")? {
            let r = &g.r;
            let shrinks = facts.is_positive(&(int(1) - r)) && facts.is_positive(&(int(1) + r));
            if r.is_one() && g.k == 0 {
                out.push(g.c);
            } else if !shrinks {
                return Err(
                    "The terms do not shrink fast enough, or it is not known that they do".into(),
                );
            }
        }
        return Ok((simplify(&add(out), facts), how));
    }
    // The same check for fractions: the total grows by one term each step, and starts with the first
    if let Some(y) = telescope(f, k, lo, &m, &whole) {
        let grown = &y - y.swap(&m, &(&m - int(1))) - f.swap(k, &m);
        let first = y.swap(&m, lo) - f.swap(k, lo);
        for gap in [grown, first] {
            if !matches!(is_zero_expr(&gap, &whole), Verdict::Proven) {
                return Err("The total found did not fit, so it was dropped".into());
            }
        }
        let e = match hi.infinite() {
            true => telescope(f, k, lo, hi, facts).ok_or("No limit found")?,
            false => y.swap(&m, hi),
        };
        let how = "the total grows by exactly one term each step";
        return Ok((simplify(&e, facts), Known::Proven(how)));
    }
    if hi.infinite()
        && let Some(e) = over_factorial(f, k, lo, &whole)
    {
        let how = "it is the series of E^x, term by term";
        return Ok((simplify(&e, facts), Known::Proven(how)));
    }
    if hi.infinite() && f.letters().len() == 1 {
        // Parts that each have a sum of their own are far easier one at a time
        let parts = expand(f).terms();
        if parts.len() > 1
            && let Ok(all) = parts
                .iter()
                .map(|p| sum(p, k, lo, hi, facts))
                .collect::<Result<Vec<_>, _>>()
        {
            let how = all.iter().map(|a| a.1.clone()).reduce(Known::weaker);
            let total = add(all.into_iter().map(|a| a.0).collect());
            return Ok((simplify(&total, facts), how.unwrap()));
        }
        let (value, digits, extra) = number(f, k, lo)?;
        // Fractions with a share of 1 + 1/2^s + 1/3^s + ... left over
        if let Some(e) = telescope(f, k, lo, hi, facts) {
            let e = simplify(&e, facts);
            let gap = settled(&e, &Point::new(), digits + 10).ok_or("No limit found")? - &value;
            if !is_zero(&gap) && size(&gap) > size(&value) - digits as isize * 3 {
                return Err("The total found did not fit, so it was dropped".into());
            }
            return Ok((e, Known::Derived(digits)));
        }
        let mut hints = name::hints(&[f], k);
        hints.extend(extra);
        let e = name::closed_form(&value, &hints, digits).ok_or("No exact form found")?;
        return Ok((e, Known::Digits(digits)));
    }
    guess(f, k, lo, hi, facts).ok_or("No exact form found".into())
}

// A rate of 0 would give 0^0 at the first term. If its coefficient has a factor
// of the rate, put that factor into the power. Never leave a new denominator.
fn join_rates(term: Expr, m: &Expr, facts: &Facts) -> Expr {
    let (mut parts, mut powers) = (vec![], vec![]);
    for p in term.factors() {
        let (base, k) = p.base_power();
        let (step, letter) = k.split_number();
        if letter == *m
            && step.is_int()
            && step > RBig::ZERO
            && !base.has(m)
            && !facts.is_not_zero(&base)
        {
            powers.push((base, k, Num(step)));
        } else {
            parts.push(p);
        }
    }
    if powers.is_empty() {
        return term;
    }
    let mut coefficient = mul(parts);
    let mut out = vec![];
    for (base, k, step) in powers {
        let rate = pow(base.clone(), step.clone());
        if let Some(left) = take_rate(&coefficient, &rate, facts) {
            coefficient = left;
            out.push(pow(base, k + step));
        } else {
            out.push(pow(base, k));
        }
    }
    out.push(coefficient);
    mul(out)
}

fn take_rate(coefficient: &Expr, rate: &Expr, facts: &Facts) -> Option<Expr> {
    let desk = Desk::new(&[coefficient, rate], facts);
    let c = desk.read(coefficient)?;
    let r = desk.read(rate)?;
    let top = c.top.divide(&r.top)?.mul(&r.bottom);
    Some(desk.write(&top) / desk.write(&c.bottom))
}

// Writes a polynomial in k as s0 + s1 k + s2 k (k - 1) + ...
pub fn falling(mut left: Vec<Expr>) -> Vec<Expr> {
    let mut out = vec![];
    for step in 0.. {
        // What is left once it is divided by k - step comes last
        let mut above = vec![];
        let mut carry = int(0);
        for a in left.iter().rev() {
            carry = &carry * int(step) + a;
            above.push(carry.clone());
        }
        let Some(s) = above.pop() else { break };
        out.push(s);
        above.reverse();
        left = above;
    }
    out
}

// The endless sum of p(k) b^k/k! for a polynomial p. Each k (k - 1) ... in p takes that many terms off k!
fn over_factorial(f: &Expr, k: &Expr, lo: &Expr, facts: &Facts) -> Option<Expr> {
    let (mut base, mut rest) = (int(1), vec![]);
    let mut shift = None;
    for part in f.factors() {
        let (b, e) = part.base_power();
        if b.is("Factorial") && e.whole() == Some(-1) && b.has(k) {
            let more = tidy(&(&b.args()[0] - k), facts).whole()?;
            if shift.replace(more).is_some() {
                return None;
            }
        } else if e.has(k) {
            let c = poly_in(&expand(&e), k)?;
            if b.has(k) || c.len() != 2 {
                return None;
            }
            rest.push(pow(b.clone(), c[0].clone()));
            base = base * pow(b, c[1].clone());
        } else {
            rest.push(part);
        }
    }
    // Count from the number under the !
    let (shift, start) = (int(shift?), lo.whole()? + shift?);
    if !(0..=500).contains(&start) {
        return None;
    }
    let p = mul(rest).swap(k, &(k - &shift)) * pow(base.clone(), -&shift);
    let mut out = vec![];
    for (n, s) in falling(poly_in(&expand(&p), k)?).into_iter().enumerate() {
        out.push(s * pow(base.clone(), int(n as i64)) * exp(base.clone()));
    }
    for n in 0..start {
        let term = p.swap(k, &int(n)) * pow(base.clone(), int(n));
        out.push(-term / call("Factorial", vec![int(n)]));
    }
    Some(add(out))
}

// 1/(k (k + 2)) is 1/2 of 1/k minus 1/(k + 2). Parts a whole number of steps apart cancel along the way,
// and only a few at both ends are left
fn telescope(f: &Expr, k: &Expr, lo: &Expr, hi: &Expr, facts: &Facts) -> Option<Expr> {
    struct Group {
        power: u32,
        shift: Expr,
        // Steps from the shift, with the number on top
        tops: Vec<(i64, Expr)>,
    }
    let rows = Rows { facts };
    let fraction = rows.read(f, k)?;
    let (whole, parts) = rows.pieces(&fraction)?;
    if !whole.is_empty() {
        return None;
    }
    let mut groups: Vec<Group> = vec![];
    for (top, i, power) in parts {
        let [shift, _] = &fraction.parts[i].0[..] else {
            return None;
        };
        // A term with no value on the way
        if tidy(&(lo + shift), facts).whole().is_some_and(|n| n <= 0) {
            return None;
        }
        let top = top[0].clone();
        let mut home = None;
        for g in &mut groups {
            if g.power == power
                && let Some(n) = tidy(&(shift - &g.shift), facts).whole()
            {
                home = Some((g, n));
                break;
            }
        }
        match home {
            Some((g, n)) => g.tops.push((n, top)),
            None => groups.push(Group {
                power,
                shift: shift.clone(),
                tops: vec![(0, top)],
            }),
        }
    }
    let mut out = vec![];
    for g in groups {
        let low = g.tops.iter().map(|t| t.0).min()?;
        let shift = g.shift + int(low);
        let term = |at: Expr| pow(at + &shift, int(-(g.power as i64)));
        let left = tidy(&add(g.tops.iter().map(|t| t.1.clone()).collect()), facts);
        if !left.is_zero() {
            // What does not cancel is a share of 1 + 1/2^s + 1/3^s + ..., less the terms before the start
            let start = tidy(&(lo + &shift), facts).whole()?;
            if !hi.infinite() || g.power < 2 || start > 500 {
                return None;
            }
            let mut rest = vec![call("Zeta", vec![int(g.power as i64)])];
            for n in 1..start {
                rest.push(-pow(int(n), int(-(g.power as i64))));
            }
            out.push(left * add(rest));
        }
        for (n, top) in g.tops {
            if n - low > 500 {
                return None;
            }
            for q in 0..n - low {
                out.push(-&top * term(lo + int(q)));
                if !hi.infinite() {
                    out.push(&top * term(hi + int(q + 1)));
                }
            }
        }
    }
    Some(add(out))
}

// An endless sum as a number, how many of its digits are right, and values its name may need
pub fn number(f: &Expr, k: &Expr, lo: &Expr) -> Result<(Big, usize, Option<Expr>), String> {
    let none = "No exact form found";
    let start = lo.whole().ok_or(none)?;
    let Sym(name) = k else {
        return Err(none.into());
    };
    let parts = expand(f).terms();
    if parts.len() > 1
        && let Ok(all) = parts
            .iter()
            .map(|p| number(p, k, lo))
            .collect::<Result<Vec<_>, _>>()
    {
        let digits = all.iter().map(|a| a.1).min().unwrap();
        let mut total = Real::new(700).int(0);
        for (v, ..) in all {
            total += v;
        }
        return Ok((total, digits, None));
    }
    let bits = 700;
    let mut real = Real::new(bits);
    let term = |real: &mut Real, i: i64| {
        let at = Point::from([(name.clone(), real.int(i))]);
        real.value(f, &at)
    };
    // Terms that shrink by a steady factor just add up. A few in a row have to be too small to matter,
    // next to what came before them and not next to 1
    let mut sum = real.int(0);
    let mut bulk = real.int(0);
    let mut quiet = 0;
    for i in 0..1500 {
        let t = term(&mut real, start + i).ok_or("A term has no value")?;
        sum += &t;
        bulk += t.clone().abs();
        quiet = if size(&t) < size(&bulk) - 230 {
            quiet + 1
        } else {
            0
        };
        if quiet > 5 {
            // What is left of terms that cancel is 0
            if size(&sum) < size(&bulk) - 200 {
                sum = real.int(0);
            }
            return Ok((sum, 56, None));
        }
    }
    // Slow ones: the totals at 8, 16, 32, ... close in on the answer in powers of 1/2
    let mut totals = vec![];
    let mut total = real.int(0);
    let mut i = 0;
    for level in 3..15 {
        while i < 1i64 << level {
            total += term(&mut real, start + i).ok_or("A term has no value")?;
            i += 1;
        }
        totals.push(total.clone());
    }
    // The first of those powers shows in how fast the steps shrink
    let n = totals.len();
    let steps = (
        &totals[n - 2] - &totals[n - 3],
        &totals[n - 1] - &totals[n - 2],
    );
    if is_zero(&steps.1) {
        return Err(none.into());
    }
    let measured = 2.0 * plain(&(&steps.0 / &steps.1)).abs().log2();
    let first = measured.round() as i64;
    if (measured - first as f64).abs() > 0.1 {
        return Err(none.into());
    }
    if first <= 0 {
        return Err(
            "The totals keep growing as far as they were followed, so there is no sum to give"
                .into(),
        );
    }
    let mut last = None;
    for order in 0..n as i64 - 1 {
        let factor = settled(
            &pow(int(2), ratio(first + 2 * order, 2)),
            &Point::new(),
            200,
        )
        .ok_or(none)?;
        let factor = factor.with_precision(bits).value();
        let mut next = vec![];
        for pair in totals.windows(2) {
            next.push((&factor * &pair[1] - &pair[0]) / (&factor - real.int(1)));
        }
        last = Some((
            next.last().ok_or(none)?.clone(),
            totals.last().ok_or(none)?.clone(),
        ));
        totals = next;
    }
    let (best, before) = last.ok_or(none)?;
    let digits = (-(size(&(&best - &before)) - size(&best)) as f64 * 0.3) as usize;
    if digits < 22 {
        return Err(none.into());
    }
    Ok((
        best,
        digits.min(56),
        Some(call("Zeta", vec![ratio(first + 2, 2)])),
    ))
}

// Work out the first totals exactly, find a rule they follow, and test it on more
fn guess(f: &Expr, k: &Expr, lo: &Expr, hi: &Expr, facts: &Facts) -> Option<(Expr, Known)> {
    let mut letters = f.letters();
    letters.extend(hi.letters());
    letters.extend(lo.letters());
    let Sym(own) = k else { return None };
    letters.remove(own);
    if letters.len() != 1 {
        return None;
    }
    let n = Sym(letters.into_iter().next()?);
    let mut values = vec![];
    for i in 0..44 {
        let at = int(i);
        let (a, b) = (lo.swap(&n, &at).whole()?, hi.swap(&n, &at).whole()?);
        let g = f.swap(&n, &at);
        let mut sum = RBig::ZERO;
        for j in a..=b {
            match g.swap(k, &int(j)) {
                Num(v) => sum += v,
                _ => return None,
            }
        }
        values.push(sum);
    }
    let m = &n;
    if let Some(y) = steady(&values, m, facts) {
        return Some((y, Known::Totals(44)));
    }
    // Taking out a factor such as n! can leave a steady rule
    for front in [
        call("Binomial", vec![int(2) * m, m.clone()]),
        call("Factorial", vec![m.clone()]),
    ] {
        let mut rest = vec![];
        for (i, v) in values.iter().enumerate() {
            let Num(b) = front.swap(m, &int(i as i64)) else {
                return None;
            };
            rest.push(v / b);
        }
        if let Some(y) = steady(&rest, m, facts) {
            return Some((simplify(&(front * y), facts), Known::Totals(44)));
        }
    }
    None
}

// A linear rule with constant coefficients that fits every value
fn steady(values: &[RBig], n: &Expr, facts: &Facts) -> Option<Expr> {
    for order in 1..=6usize {
        let rows: Vec<Vec<Expr>> = (0..order)
            .map(|i| (0..=order).map(|j| Num(values[i + j].clone())).collect())
            .collect();
        let Some(c) = solve_rows(rows, facts) else {
            continue;
        };
        let good = (0..values.len() - order).all(|i| {
            let mut sum = RBig::ZERO;
            for (j, c) in c.iter().enumerate() {
                if let Num(c) = c {
                    sum += c * &values[i + j];
                }
            }
            sum == values[i + order]
        });
        if !good {
            continue;
        }
        let mut a = vec![int(1)];
        for j in (0..order).rev() {
            a.push(-&c[j]);
        }
        let first: Vec<Expr> = values[..order].iter().map(|v| Num(v.clone())).collect();
        let m = sym("m$");
        let y = recur(&a, &int(0), &first, &m, facts)?;
        return Some(simplify(&expand(&y.swap(&m, n)), facts));
    }
    None
}
