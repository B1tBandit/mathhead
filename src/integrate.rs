use super::{
    calculus::{Wave, diff, jumps, limit, line, poly_in, waves},
    corners,
    expr::{
        Call, Expr, Name, Num, Sym, add, call, exp, expand, int, mul, negative, pow, ratio, raw,
        sqrt, sym,
    },
    fraction::{Row, Rows, write},
    name::{self, Known},
    pieces::edges,
    real::{Big, End, Point, Real, integral, is_neg, plain, settled, size},
    simplify::{Facts, Verdict, is_zero_expr, show_point, simplify, tidy, weight},
};
use std::collections::BTreeSet;

fn binomial(n: u32, k: u32) -> Expr {
    call("Binomial", vec![int(n as i64), int(k as i64)])
}

// A formula whose slope is f. It is not checked here
fn antiderivative(f: &Expr, x: &Expr, facts: &Facts, depth: usize) -> Option<Expr> {
    if depth > 6 {
        return None;
    }
    let (front, f) = f.split_letter(x);
    if f.is_one() {
        return Some(front * x);
    }
    let inner = piece(&f, x, facts, depth)?;
    Some(front * inner)
}

fn piece(f: &Expr, x: &Expr, facts: &Facts, depth: usize) -> Option<Expr> {
    if let Some(w) = waves(f, x)
        && let Some(sum) = w
            .iter()
            .map(|p| wave_area(p, x, facts))
            .collect::<Option<Vec<_>>>()
    {
        return Some(add(sum));
    }
    if let Some(out) = known_area(f, x) {
        return Some(out);
    }
    if f.is("Plus") {
        let parts: Option<Vec<_>> = f
            .args()
            .iter()
            .map(|t| antiderivative(t, x, facts, depth))
            .collect();
        if let Some(p) = parts {
            return Some(add(p));
        }
    }
    if let Some(out) = fraction_area(f, x, facts) {
        return Some(out);
    }
    if let Some(out) = root_area(f, x, facts) {
        return Some(out);
    }
    if let Some(out) = by_swap(f, x, facts, depth) {
        return Some(out);
    }
    if let Some(out) = by_parts(f, x, facts, depth) {
        return Some(out);
    }
    let open = expand(f);
    if open != *f && open.is("Plus") {
        return antiderivative(&open, x, facts, depth + 1);
    }
    if let Some(out) = half_angle(f, x, facts, depth) {
        return Some(out);
    }
    // Tanh and the like are fractions of E^x
    let grown = f.swap_with(&mut |p| {
        let a = p.args().first().filter(|a| a.has(x))?.clone();
        let (up, down) = (exp(a.clone()), exp(-a));
        match p.head() {
            "Sinh" => Some((up - down) / int(2)),
            "Cosh" => Some((up + down) / int(2)),
            "Tanh" => Some((&up - &down) / (up + down)),
            _ => None,
        }
    });
    if grown == *f || depth > 3 {
        return None;
    }
    by_swap(&simplify(&grown, facts), x, facts, depth + 1)
}

// Areas of one function of a x + b that are short to write
fn known_area(f: &Expr, x: &Expr) -> Option<Expr> {
    let (b, k) = f.base_power();
    if k.has(x) {
        return None;
    }
    let line = |e: &Expr| poly_in(e, x).filter(|c| c.len() == 2).map(|c| c[1].clone());
    if let Some(a) = line(&b) {
        let up = &k + int(1);
        return (!up.is_zero()).then(|| pow(b, up.clone()) / (up * a));
    }
    let inner = b.args().first()?.clone();
    let a = line(&inner)?;
    let one = |h: &str| call(h, vec![inner.clone()]);
    let log = |e: Expr| call("Log", vec![e]);
    let area = match (b.head(), k.whole()?) {
        ("Tanh", 1) => log(one("Cosh")),
        ("Tanh", 2) => &inner - one("Tanh"),
        ("Cosh", -2) => one("Tanh"),
        ("Tan", 1) => -log(call("Abs", vec![one("Cos")])),
        ("Tan", 2) => one("Tan") - &inner,
        ("Cos", -2) => one("Tan"),
        ("Sin", -2) => -one("Cos") / one("Sin"),
        _ => return None,
    };
    Some(area / a)
}

// x^n E^(a x) Cos[b x + p], and x^n E^(-a x^2 + b x)
fn wave_area(w: &Wave, x: &Expr, facts: &Facts) -> Option<Expr> {
    let power = |k: u32| pow(x.clone(), int(k as i64));
    if !w.quad.is_zero() {
        if w.turn.is_some() || !facts.is_negative(&w.quad) {
            return None;
        }
        // Step the power of x down until only the bell curve is left
        let a = -&w.quad;
        let bell = exp(&w.quad * power(2) + &w.rate * x);
        let root = sqrt(a.clone());
        let base = sqrt(sym("Pi")) / (int(2) * &root)
            * exp(pow(w.rate.clone(), int(2)) / (int(4) * &a))
            * call("Erf", vec![&root * x - &w.rate / (int(2) * &root)]);
        let two_a = int(2) * &a;
        let mut areas = vec![base];
        for n in 1..=w.n {
            let mut next =
                -power(n - 1) * &bell / &two_a + &w.rate / &two_a * &areas[n as usize - 1];
            if n > 1 {
                next = next + int(n as i64 - 1) / &two_a * &areas[n as usize - 2];
            }
            areas.push(next);
        }
        return Some(&w.c * areas.pop().unwrap());
    }
    let grow = exp(&w.rate * x);
    let Some((cos, b, phase)) = &w.turn else {
        if w.rate.is_zero() {
            return Some(&w.c * power(w.n + 1) / int(w.n as i64 + 1));
        }
        let mut out = vec![];
        let mut c = int(1) / &w.rate;
        for k in 0..=w.n {
            out.push(&c * power(w.n - k));
            c = -c * int((w.n - k) as i64) / &w.rate;
        }
        return Some(&w.c * add(out) * grow);
    };
    // Cos is the real part of E^(i b x), so divide by (a + i b) over and over
    let size = pow(w.rate.clone(), int(2)) + pow(b.clone(), int(2));
    let (mut re, mut im) = (&w.rate / &size, -b / &size);
    let step = (re.clone(), im.clone());
    let (mut p, mut q) = (vec![], vec![]);
    for k in 0..=w.n {
        p.push(&re * power(w.n - k));
        q.push(&im * power(w.n - k));
        let m = -int((w.n - k) as i64);
        (re, im) = (
            &m * (&re * &step.0 - &im * &step.1),
            &m * (&re * &step.1 + &im * &step.0),
        );
    }
    let angle = b * x + phase;
    let (c, s) = (call("Cos", vec![angle.clone()]), call("Sin", vec![angle]));
    let (p, q) = (add(p), add(q));
    let inside = if *cos { p * c - q * s } else { p * s + q * c };
    Some(&w.c * grow * inside)
}

fn fraction_area(f: &Expr, x: &Expr, facts: &Facts) -> Option<Expr> {
    let rows = Rows { facts };
    let frac = rows.read(f, x)?;
    let (whole, pieces) = rows.pieces(&frac)?;
    let mut out = vec![];
    for (k, c) in whole.iter().enumerate() {
        out.push(c * pow(x.clone(), int(k as i64 + 1)) / int(k as i64 + 1));
    }
    let log = |e: Expr| call("Log", vec![call("Abs", vec![e])]);
    for (top, i, power) in pieces {
        let p = &frac.parts[i].0;
        if p.len() == 2 {
            let line = write(p, x);
            out.push(if power == 1 {
                &top[0] * log(line)
            } else {
                let k = 1 - power as i64;
                &top[0] * pow(line, int(k)) / int(k)
            });
            continue;
        }
        if p.len() != 3 {
            return None;
        }
        // (a x + b) over a curve: the slope of the curve, plus what is left
        let curve = write(p, x);
        let a = top.get(1).cloned().unwrap_or(int(0));
        let b = tidy(&(&top[0] - &a * &p[1] / int(2)), facts);
        if !a.is_zero() {
            out.push(if power == 1 {
                &a / int(2) * log(curve.clone())
            } else {
                let k = 1 - power as i64;
                &a / int(2 * k) * pow(curve.clone(), int(k))
            });
        }
        if b.is_zero() {
            continue;
        }
        let u = x + &p[1] / int(2);
        let d = tidy(&(&p[0] - &p[1] * &p[1] / int(4)), facts);
        let mut area = if facts.is_positive(&d) {
            let root = simplify(&sqrt(d.clone()), facts);
            call("ArcTan", vec![&u / &root]) / root
        } else if facts.is_negative(&d) {
            let root = simplify(&sqrt(-&d), facts);
            (log(&u - &root) - log(&u + &root)) / (int(2) * root)
        } else {
            return None;
        };
        for k in 2..=power as i64 {
            let down = int(2 * (k - 1)) * &d;
            area = &u / (&down * pow(curve.clone(), int(k - 1))) + int(2 * k - 3) / down * area;
        }
        out.push(b * area);
    }
    Some(add(out))
}

// Polynomial times or over the square root of a quadratic
fn root_area(f: &Expr, x: &Expr, facts: &Facts) -> Option<Expr> {
    let mut inside = None;
    let mut rest = vec![];
    for p in f.factors() {
        let (b, k) = p.base_power();
        if let Num(n) = &k
            && *n.denominator() == 2u8.into()
            && b.has(x)
            && inside.is_none()
        {
            inside = Some(b.clone());
            // sqrt(q)^3 is q^2 / sqrt(q)
            let whole = (&k + ratio(1, 2)).whole()?;
            if whole < 0 {
                return None;
            }
            rest.push(pow(b, int(whole)));
        } else {
            rest.push(p);
        }
    }
    let q = poly_in(&inside?, x)?;
    if q.len() != 3 {
        return None;
    }
    let mut top = poly_in(&mul(rest), x)?;
    if top.len() > 12 {
        return None;
    }
    // P / sqrt(q) is the slope of R sqrt(q), plus a number over sqrt(q)
    let root = sqrt(write(&q, x));
    let mut r: Row = vec![];
    while top.len() > 1 {
        let n = top.len() as i64 - 1;
        let c = tidy(&(top.last().unwrap() / (int(n) * &q[2])), facts);
        // The slope of c x^(n-1) sqrt(q), times sqrt(q)
        let base = pow(x.clone(), int(n - 1));
        let curve = write(&q, x);
        let slope = &c * (diff(&base, x) * &curve + &base * diff(&curve, x) / int(2));
        let left = write(&top, x) - slope;
        top = poly_in(&tidy(&left, facts), x)?;
        r.push(c * base);
        if top.len() as i64 > n {
            return None;
        }
    }
    let mut out = add(r) * &root;
    if let Some(c) = top.first() {
        let half = &q[1] / (int(2) * &q[2]);
        let u = x + &half;
        let left = tidy(&(&q[0] / &q[2] - &half * &half), facts);
        let area = if facts.is_negative(&q[2]) {
            // c0 - a u^2 with room to spare
            let r2 = simplify(&-&left, facts);
            if !facts.is_positive(&r2) {
                return None;
            }
            call("ArcSin", vec![u / sqrt(r2)]) / sqrt(-&q[2])
        } else if facts.is_positive(&q[2]) {
            let a = sqrt(q[2].clone());
            if facts.is_positive(&left) {
                call("ArcSinh", vec![u / sqrt(left)]) / a
            } else {
                call("Log", vec![call("Abs", vec![u * &a + root])]) / a
            }
        } else {
            return None;
        };
        out = out + c * area;
    }
    Some(out)
}

// Every part of f that could stand in for u
pub fn inner_parts(e: &Expr, x: &Expr, out: &mut BTreeSet<Expr>) {
    let Call(head, args) = e else { return };
    if !e.has(x) {
        return;
    }
    for a in args {
        inner_parts(a, x, out);
        if a.has(x) && a != x && !a.is("List") {
            out.insert(a.clone());
        }
    }
    if &**head == "Power" {
        // x^6 may be u^3 with u = x^2
        if let Some(k) = args[1].whole() {
            for d in 2..k.abs() {
                if k % d == 0 {
                    out.insert(pow(args[0].clone(), int(d)));
                }
            }
        }
    } else if !matches!(&**head, "Plus" | "Times") {
        out.insert(e.clone());
    }
}

// Write e with u in place of part. Powers of the part count too
pub fn swap_power(e: &Expr, part: &Expr, u: &Expr) -> Expr {
    let (b, k) = part.base_power();
    e.swap_with(&mut |p| {
        if p == part {
            return Some(u.clone());
        }
        let (b2, k2) = p.base_power();
        if b2 == b && (p.is("Power") || part.is("Power")) {
            let n = (k2 / &k).whole()?;
            return Some(pow(u.clone(), int(n)));
        }
        None
    })
}

fn by_swap(f: &Expr, x: &Expr, facts: &Facts, depth: usize) -> Option<Expr> {
    let mut all = BTreeSet::new();
    inner_parts(f, x, &mut all);
    let mut all: Vec<Expr> = all.into_iter().collect();
    all.sort_by_key(|p| std::cmp::Reverse(p.size()));
    let u = sym(&format!("u{depth}$"));
    for part in &all {
        let slope = diff(part, x);
        if slope.is_zero() || slope.has_head(&["Derivative", "D", "Piecewise"]) {
            continue;
        }
        for left in [f / &slope, simplify(&(f / &slope), facts)] {
            let mut new = swap_power(&left, part, &u);
            // With u = Log[a x + b], the x left over is (E^u - b)/a
            if new.has(x)
                && part.is("Log")
                && let Some(line) = poly_in(&part.args()[0], x)
                && line.len() == 2
            {
                new = new.swap(x, &((exp(u.clone()) - &line[0]) / &line[1]));
            }
            if new.has(x) || new.undefined() {
                continue;
            }
            if let Some(area) = antiderivative(&new, &u, facts, depth + 1) {
                return Some(area.swap(&u, part));
            }
            break;
        }
    }
    // A root of a line: put the root itself in charge
    for part in &all {
        let (b, k) = part.base_power();
        let (Num(k), Some(line)) = (k, poly_in(&b, x)) else {
            continue;
        };
        if k.is_int() || line.len() != 2 {
            continue;
        }
        let q = i64::try_from(k.denominator().clone()).ok()?;
        let place = (pow(u.clone(), int(q)) - &line[0]) / &line[1];
        let positive = facts.with(&raw("Less", vec![int(0), u.clone()]));
        let new = f.swap_with(&mut |p| {
            let (b2, k2) = p.base_power();
            (b2 == b && p.is("Power")).then(|| pow(u.clone(), k2 * int(q)))
        });
        let new = new.swap(x, &place) * int(q) * pow(u.clone(), int(q - 1)) / &line[1];
        let new = simplify(&new, &positive);
        if new.has(x) {
            continue;
        }
        if let Some(area) = antiderivative(&new, &u, &positive, depth + 1) {
            return Some(area.swap(&u, &pow(b, ratio(1, q))));
        }
    }
    None
}

fn by_parts(f: &Expr, x: &Expr, facts: &Facts, depth: usize) -> Option<Expr> {
    let hard = [
        "Log", "ArcTan", "ArcSin", "ArcCos", "ArcSinh", "ArcTanh", "ArcCosh", "Erf",
    ];
    let factors = f.factors();
    for (i, g) in factors.iter().enumerate() {
        let (b, k) = g.base_power();
        if !hard.contains(&b.head()) || k.whole().is_none_or(|k| k < 1) {
            continue;
        }
        let mut others = factors.clone();
        others.remove(i);
        let left = antiderivative(&mul(others), x, facts, depth + 1)?;
        let rest = simplify(&(&left * diff(g, x)), facts);
        let area = antiderivative(&rest, x, facts, depth + 1)?;
        return Some(left * g - area);
    }
    None
}

// Fractions of Sin and Cos, with t = Tan[x/2]
fn half_angle(f: &Expr, x: &Expr, facts: &Facts, depth: usize) -> Option<Expr> {
    if !f.has_head(&["Sin", "Cos", "Tan"]) || depth > 2 {
        return None;
    }
    let mut angle = None;
    let mut good = true;
    f.swap_with(&mut |p| {
        if matches!(p.head(), "Sin" | "Cos" | "Tan") && p.has(x) {
            let a = p.args()[0].clone();
            if angle.as_ref().is_some_and(|b| *b != a) {
                good = false;
            }
            angle = Some(a);
            return Some(int(1));
        }
        None
    });
    let angle = angle?;
    let line = poly_in(&angle, x)?;
    if !good || line.len() != 2 {
        return None;
    }
    let t = sym(&format!("t{depth}$"));
    let square = pow(t.clone(), int(2));
    let down = int(1) + &square;
    let new = f.swap_with(&mut |p| match p.head() {
        _ if !p.has(x) => None,
        "Sin" => Some(int(2) * &t / &down),
        "Cos" => Some((int(1) - &square) / &down),
        "Tan" => Some(int(2) * &t / (int(1) - &square)),
        _ => None,
    });
    if new.has(x) {
        return None;
    }
    let new = simplify(&(new * int(2) / (&down * &line[1])), facts);
    let area = antiderivative(&new, &t, facts, depth + 1)?;
    Some(area.swap(&t, &call("Tan", vec![angle / int(2)])))
}

// The bell curve family over a whole or a half line
fn bell_area(f: &Expr, x: &Expr, lo: &Expr, hi: &Expr, facts: &Facts) -> Option<Expr> {
    let w = waves(f, x)?;
    if !hi.infinite() || w.iter().any(|p| !facts.is_negative(&p.quad)) {
        return None;
    }
    let whole = lo.infinite();
    if !whole && !lo.is_zero() {
        return None;
    }
    let mut out = vec![];
    for p in &w {
        let a = -&p.quad;
        let four = int(4) * &a;
        let (turn, phase, cos) = match &p.turn {
            Some((cos, b, phase)) => (b.clone(), phase.clone(), *cos),
            None => (int(0), int(0), true),
        };
        let even = p.rate.is_zero() && phase.is_zero() && (p.n % 2 == 0) == cos;
        if !whole && !even {
            if !p.rate.is_zero() || p.turn.is_some() {
                return None;
            }
            let m = int(p.n as i64 + 1) / int(2);
            out.push(&p.c * call("Gamma", vec![m.clone()]) / (int(2) * pow(a.clone(), m)));
            continue;
        }
        // Mean (rate + i turn) / 2a and spread 1 / 2a, kept as a real and an imaginary part
        let two = int(2) * &a;
        let mean = (&p.rate / &two, &turn / &two);
        let mut powers = vec![(int(1), int(0))];
        for k in 0..p.n as usize {
            let (r, i) = &powers[k];
            powers.push((r * &mean.0 - i * &mean.1, r * &mean.1 + i * &mean.0));
        }
        let (mut re, mut im) = (vec![], vec![]);
        for j in 0..=p.n / 2 {
            let mut c = int(1);
            for m in 0..j {
                c = c * int(2 * m as i64 + 1);
            }
            let c = c * binomial(p.n, 2 * j) / pow(two.clone(), int(j as i64));
            let (r, i) = &powers[(p.n - 2 * j) as usize];
            re.push(&c * r);
            im.push(&c * i);
        }
        let (re, im) = (add(re), add(im));
        let size = exp((pow(p.rate.clone(), int(2)) - pow(turn.clone(), int(2))) / &four);
        let angle = phase + int(2) * &p.rate * &turn / &four;
        let (c, s) = (call("Cos", vec![angle.clone()]), call("Sin", vec![angle]));
        let inside = if cos {
            re * c - im * s
        } else {
            re * s + im * c
        };
        let half = if whole { int(1) } else { ratio(1, 2) };
        out.push(half * &p.c * sqrt(sym("Pi") / &a) * size * inside);
    }
    Some(add(out))
}

pub fn indefinite(f: &Expr, x: &Expr, facts: &Facts) -> Option<(Expr, Known)> {
    let area = antiderivative(f, x, facts, 0)?;
    let area = simplify(&area, facts);
    // Its slope would be right and the area across a jump still wrong
    if jumps(&area, x) {
        return None;
    }
    match is_zero_expr(&(diff(&area, x) - f), facts) {
        Verdict::Proven => Some((area, Known::Proven("its slope is the integrand"))),
        Verdict::Likely(n) => Some((area, Known::Digits(n))),
        _ => None,
    }
}

// Between the ends of an antiderivative
fn by_rules(
    f: &Expr,
    x: &Expr,
    lo: &Expr,
    hi: &Expr,
    facts: &Facts,
    inside: &Facts,
) -> Option<Expr> {
    if let Some(e) = bell_area(f, x, lo, hi, facts) {
        return Some(e);
    }
    let area = antiderivative(f, x, inside, 0)?;
    let end = |to: &Expr, up: bool| -> Option<Expr> {
        if !to.infinite() {
            let v = area.swap(x, to);
            if !v.undefined() && !v.has(&sym("Infinity")) {
                return Some(v);
            }
        }
        limit(&area, x, to, up, facts)
    };
    Some(end(hi, false)? - end(lo, true)?)
}

// The slope by a letter can be easier than the area itself, as with E^(-a x) Sin[b x]/x.
// These are candidates. The caller holds each one to the real area
fn by_letter(f: &Expr, x: &Expr, lo: &Expr, hi: &Expr, facts: &Facts, inside: &Facts) -> Vec<Expr> {
    let mut out = vec![];
    for l in f.letters() {
        let p = Sym(l);
        if p == *x || lo.has(&p) || hi.has(&p) {
            continue;
        }
        let slope = simplify(&diff(f, &p), inside);
        if slope.size() > 2 * f.size() + 10 {
            continue;
        }
        let Some(area) = by_rules(&slope, x, lo, hi, facts, inside) else {
            continue;
        };
        let Some(up) = antiderivative(&simplify(&area, facts), &p, facts, 0) else {
            continue;
        };
        // The letter at 0 or without end often leaves nothing to add up
        if f.swap(&p, &int(0)).is_zero()
            && let Some(start) = limit(&up, &p, &int(0), true, facts)
        {
            out.push(&up - start);
        }
        if facts.is_positive(&p)
            && let Some(end) = limit(&up, &p, &sym("Infinity"), false, facts)
            && !end.infinite()
        {
            out.push(&up - end);
        }
        // Otherwise one plain value of the area gives the constant
        let mut letters = f.letters();
        letters.extend(up.letters());
        if let Sym(own) = x {
            letters.remove(own);
        }
        if letters.len() == 1
            && let Some(at) = facts.sample(&letters, 9)
            && let Some(want) = area_at(f, x, lo, hi, &at)
            && let Some(got) = settled(&up, &at, 60)
        {
            let gap = &want - &got;
            if size(&gap) < size(&want).max(size(&got)) - 150 {
                out.push(up);
            } else if let Some(c) = name::closed_form(&gap, &[], 50) {
                out.push(up + c);
            }
        }
    }
    out
}

// Values for the letters that a formula is held to. Some are aimed, so that a pole or a step falls inside the range
fn trials(f: &Expr, x: &Name, lo: &Expr, hi: &Expr, facts: &Facts) -> Vec<Point> {
    let mut letters = f.letters();
    letters.extend(lo.letters());
    letters.extend(hi.letters());
    letters.remove(x);
    if letters.is_empty() {
        return vec![Point::new()];
    }
    let mut out: Vec<Point> = (1..=8).filter_map(|s| facts.sample(&letters, s)).collect();
    let Some(first) = out.first().cloned() else {
        return out;
    };
    let mut real = Real::new(200);
    // Where a line in this letter gets to a value
    let mut aim = |u: &Expr, l: &Name, want: f64, at: &Point| -> Option<f64> {
        let slope = line(u, &Sym(l.clone()))?;
        let start = real.value(&u.swap(&Sym(l.clone()), &int(0)), at)?;
        let v = plain(&((real.float(want) - start) / real.value(&slope, at)?));
        v.is_finite().then_some(v)
    };
    let end = |e: &Expr| match e.infinite() {
        true => None,
        false => Real::new(200).value(e, &first).map(|v| plain(&v)),
    };
    let (a, b) = (end(lo), end(hi));
    let inside = match (a, b) {
        (Some(a), Some(b)) => a + 0.37 * (b - a),
        (Some(a), None) => a + 1.3,
        (None, Some(b)) => b - 1.3,
        _ => 0.7,
    };
    let mut all = BTreeSet::new();
    edges(f, &mut all);
    let mut aimed = vec![];
    for (u, repeats) in &all {
        let mut at = first.clone();
        at.insert(x.clone(), Real::new(200).float(inside));
        for l in u.letters().into_iter().filter(|l| l != x) {
            aimed.extend(aim(u, &l, 0.0, &at).map(|v| (l, v)));
        }
        for k in if *repeats { -2..=2 } else { 0..=0 } {
            let Some(edge) = aim(u, x, k as f64, &first) else {
                continue;
            };
            for (moves, other) in [(hi, a), (lo, b)] {
                let past = match other {
                    Some(o) => o + 1.5 * (edge - o),
                    None => edge,
                };
                for l in moves.letters() {
                    aimed.extend(aim(moves, &l, past, &first).map(|v| (l, v)));
                }
            }
        }
    }
    for (l, v) in aimed.into_iter().take(16) {
        let mut at = first.clone();
        at.insert(l, Real::new(400).float(v));
        let fits = |c: &Expr| Real::new(400).holds(c, &at) == Some(true);
        if facts.condition().iter().all(fits) {
            out.push(at);
        }
    }
    out
}

// Is the formula the real area at each of these points?
fn holds_up(e: &Expr, areas: &[(Point, Option<Big>)]) -> Result<bool, String> {
    let mut good = false;
    let mut none = None;
    for (at, want) in areas {
        match (want, settled(e, at, 60)) {
            (Some(want), Some(got)) => {
                if *want != got && size(&(want - &got)) > size(want) - 90 {
                    return Ok(false);
                }
                good = true;
            }
            (None, Some(_)) if !at.is_empty() => none = none.or(Some(at)),
            _ => {}
        }
    }
    match none {
        Some(at) if good => Err(format!(
            "It depends on the letters. At {} no area was found. Say which values they can have in Assumptions",
            show_point(at)
        )),
        _ => Ok(good),
    }
}

// The area, how it is known, and what it takes for granted about the order of the ends
pub fn definite(
    f: &Expr,
    x: &Expr,
    lo: &Expr,
    hi: &Expr,
    facts: &Facts,
) -> Result<(Expr, Known, Option<Expr>), String> {
    let Sym(name) = x else {
        return Err(format!("{x} is not a letter"));
    };
    let areas = |facts: &Facts| -> Vec<(Point, Option<Big>)> {
        let mut out = vec![];
        for at in trials(f, name, lo, hi, facts) {
            let area = area_at(f, x, lo, hi, &at);
            out.push((at, area));
        }
        out
    };
    if lo == hi {
        return Ok((int(0), Known::Proven("the range is empty"), None));
    }
    if f.is_zero() {
        return Ok((int(0), Known::Proven("there is nothing to add up"), None));
    }
    match corners::order(lo, hi, facts) {
        Some(1) => {
            let (e, known, _) = definite(f, x, hi, lo, facts)?;
            return Ok((-e, known, None));
        }
        Some(_) => {}
        None => {
            let up = raw("Less", vec![lo.clone(), hi.clone()]);
            let down = raw("Less", vec![hi.clone(), lo.clone()]);
            let (e, known, _) = definite(f, x, lo, hi, &facts.with(&up))?;
            let turned = areas(&facts.with(&down));
            let both = turned.is_empty() || holds_up(&e, &turned) == Ok(true);
            return Ok((e, known, (!both).then_some(up)));
        }
    }
    if let Some(cut) = corners::split(f, x, lo, hi, facts)?
        && cut.exact
    {
        let mut parts = vec![];
        let mut known = Known::Proven("there is nothing to add up");
        for p in &cut.parts {
            let Ok((e, k, _)) = definite(&p.f, x, &p.lo, &p.hi, facts) else {
                break;
            };
            parts.push(e);
            known = known.weaker(k);
        }
        if parts.len() == cut.parts.len() {
            return Ok((simplify(&add(parts), facts), known, None));
        }
    }
    let mut inside = facts.clone();
    if !lo.infinite() {
        inside.learn(&raw("Less", vec![lo.clone(), x.clone()]));
    }
    if !hi.infinite() {
        inside.learn(&raw("Less", vec![x.clone(), hi.clone()]));
    }

    let mut letters: BTreeSet<_> = f.letters();
    letters.extend(lo.letters());
    letters.extend(hi.letters());
    if let Sym(s) = x {
        letters.remove(s);
    }
    let by_rules = by_rules(f, x, lo, hi, facts, &inside);
    if by_rules.as_ref().is_some_and(|e| e.infinite()) {
        return Err("It grows without limit".into());
    }
    let areas = areas(facts);
    // The second way only runs when the first one gives nothing that holds up
    let more = || by_letter(f, x, lo, hi, facts, &inside);
    for e in by_rules
        .into_iter()
        .chain(std::iter::once_with(more).flatten())
    {
        if e.undefined() {
            continue;
        }
        let short = simplify(&e, facts);
        let e = if weight(&short) < weight(&e) {
            short
        } else {
            e
        };
        // An antiderivative can jump inside the range, so compare with the area itself
        if holds_up(&e, &areas)? {
            return Ok((e, Known::Derived(27), None));
        }
    }
    if letters.is_empty() {
        let Some(v) = areas.into_iter().next().and_then(|a| a.1) else {
            return Err("The area does not settle. It may be infinite, or swing too much".into());
        };
        let extra = name::hints(&[f, lo, hi], x);
        if let Some(e) = name::closed_form(&v, &extra, 56) {
            return Ok((e, Known::Digits(56), None));
        }
        return Err(format!(
            "No exact form found. The value is {}",
            name::decimal(&v, 30)
        ));
    }
    if let Some(e) = name::with_letters(&letters, facts, &mut |at| area_at(f, x, lo, hi, at))
        && holds_up(&e, &areas)?
    {
        return Ok((e, Known::Digits(40), None));
    }
    Err("No exact form found. If it depends on the letters, say which values they can have in Assumptions".into())
}

// The area for given numbers, with the range split where the integrand has a corner
pub fn area_at(f: &Expr, x: &Expr, lo: &Expr, hi: &Expr, at: &Point) -> Option<Big> {
    let Sym(name) = x else { return None };
    if f.is_zero() {
        return Some(Real::new(520).int(0));
    }
    if at.is_empty()
        && let Ok(Some(cut)) = corners::split(f, x, lo, hi, &Facts::default())
    {
        let mut parts = vec![];
        for p in &cut.parts {
            parts.push(area_at(&p.f, x, &p.lo, &p.hi, at)?);
        }
        return total(parts);
    }
    let end = |e: &Expr| -> Option<End> {
        if e.infinite() {
            return Some(if e.leading_minus() {
                End::Down
            } else {
                End::Up
            });
        }
        // Enough digits to measure from the end even very close to it
        let mut real = Real::new(2700);
        let at: Point = at
            .iter()
            .map(|(k, v)| (k.clone(), v.clone().with_precision(2700).value()))
            .collect();
        Some(End::At(real.value(e, &at)?))
    };
    let (a, b) = (end(lo)?, end(hi)?);
    if let (End::At(p), End::At(q)) = (&a, &b)
        && p > q
    {
        return Some(-area_at(f, x, hi, lo, at)?);
    }
    let mut stops = vec![a];
    if let (End::At(p), End::At(q)) = (&stops[0], &b) {
        let mut found = vec![];
        for u in bends(f, x) {
            found.extend(crossings(&u, name, at, plain(p), plain(q)));
        }
        found.sort_by(|a, b| a.partial_cmp(b).unwrap());
        stops.extend(found.into_iter().map(End::At));
    }
    stops.push(b);
    let mut parts = vec![];
    for pair in stops.windows(2) {
        parts.push(integral(f, name, at, &pair[0], &pair[1])?);
    }
    total(parts)
}

fn total(parts: Vec<Big>) -> Option<Big> {
    let most = parts.iter().map(size).max()?;
    let sum = parts.into_iter().reduce(|a, b| a + b)?;
    // Pieces that cancel leave nothing but rounding
    Some(if size(&sum) < most - 180 {
        Real::new(520).int(0)
    } else {
        sum
    })
}

// Where Abs and the like change their formula, for a range with letters at plain values.
// Also where a bottom is smallest, since 1/(x^2 + 1/10^6) has a peak there that is too sharp to come across
fn bends(e: &Expr, x: &Expr) -> Vec<Expr> {
    let mut out = vec![];
    match e.head() {
        "Abs" | "Sign" | "UnitStep" | "HeavisideTheta" => out.push(e.args()[0].clone()),
        "Max" | "Min" => {
            for (i, a) in e.args().iter().enumerate() {
                for b in &e.args()[i + 1..] {
                    out.push(a - b);
                }
            }
        }
        "Less" | "LessEqual" => out.push(&e.args()[1] - &e.args()[0]),
        "Power" if e.args()[0].has(x) && e.args()[1].num().is_some_and(negative) => {
            out.push(diff(&e.args()[0], x));
        }
        _ => {}
    }
    for a in e.args() {
        out.extend(bends(a, x));
    }
    out
}

// Places where u changes sign, to full precision
fn crossings(u: &Expr, x: &super::expr::Name, at: &Point, lo: f64, hi: f64) -> Vec<Big> {
    let mut real = Real::new(540);
    let mut out = vec![];
    let mut at = at.clone();
    let mut value = |real: &mut Real, t: &Big| {
        at.insert(x.clone(), t.clone());
        real.value(u, &at)
    };
    let steps = 200;
    let mut last: Option<(Big, bool)> = None;
    for k in 0..=steps {
        let t = real.float(lo + (hi - lo) * (k as f64 + 0.5) / (steps as f64 + 1.0));
        let Some(v) = value(&mut real, &t) else {
            last = None;
            continue;
        };
        let down = is_neg(&v);
        if let Some((from, was)) = &last
            && *was != down
        {
            let (mut a, mut b) = (from.clone(), t.clone());
            for _ in 0..540 {
                let m = (&a + &b) / real.int(2);
                match value(&mut real, &m) {
                    Some(v) if is_neg(&v) == *was => a = m,
                    Some(_) => b = m,
                    None => break,
                }
            }
            out.push(a);
        }
        last = Some((t, down));
    }
    out
}
