use super::{
    calculus::{diff, poly_in},
    eval::{Machine, flat_and, letter_list, on_each, uncovered},
    expr::{
        Expr, Num, add, call, expand, gcd, int, list, mul, negate, pow, ratio, raw, small, sqrt,
        sym,
    },
    fraction::{self, Row, Rows},
    gaps::gaps,
    poly,
    simplify::{Desk, Facts, Verdict, is_zero_expr, tidy},
};
use anyhow::{Result, anyhow, bail, ensure};
use dashu::rational::RBig;

// Functions that take a formula apart, or put it in another form
pub fn apply(m: &mut Machine, head: &str, args: &[Expr]) -> Option<Result<Expr>> {
    let known = [
        "Numerator",
        "Denominator",
        "Collect",
        "Apart",
        "Exponent",
        "PolynomialQuotient",
        "PolynomialRemainder",
        "PolynomialGCD",
        "PolynomialLCM",
        "Resultant",
        "Discriminant",
        "TrigExpand",
        "TrigReduce",
        "InterpolatingPolynomial",
        "Fit",
        "FindFit",
        "FunctionDomain",
        "ArcLength",
    ];
    known.contains(&head).then(|| run(m, head, args))
}

fn run(m: &mut Machine, head: &str, args: &[Expr]) -> Result<Expr> {
    let facts = m.facts.clone();
    let row = |e: &Expr, x: &Expr| {
        let found = poly_in(&tidy(e, &facts), x).or_else(|| poly_in(&expand(e), x));
        found.ok_or_else(|| anyhow!("{head}: {e} is not a polynomial in {x}"))
    };
    match head {
        "Numerator" | "Denominator" => Ok(on_each(&args[0], &mut |e| {
            let [top, bottom] = halves(e);
            if head == "Numerator" { top } else { bottom }
        })),
        "Collect" => {
            let letters = letter_list(&args[1]);
            collect(&args[0], &letters)
                .ok_or_else(|| anyhow!("{head}: not a polynomial in {}", args[1]))
        }
        "Apart" => {
            let x = match args.get(1) {
                Some(x) => x.clone(),
                None => {
                    let all: Vec<_> = args[0].letters().into_iter().collect();
                    ensure!(all.len() == 1, "Say which letter, as in Apart[f, x]");
                    sym(&all[0])
                }
            };
            apart(&args[0], &x, &facts)
                .ok_or_else(|| anyhow!("Apart: not a fraction of polynomials in {x}"))
        }
        "Exponent" => {
            let c = row(&args[0], &args[1])?;
            Ok(match c.iter().rposition(|k| !k.is_zero()) {
                Some(k) => int(k as i64),
                None => -sym("Infinity"),
            })
        }
        "PolynomialQuotient" | "PolynomialRemainder" => {
            let x = &args[2];
            let (a, mut b) = (row(&args[0], x)?, row(&args[1], x)?);
            while b.last().is_some_and(|k| k.is_zero()) {
                b.pop();
            }
            ensure!(!b.is_empty(), "{head}: cannot divide by 0");
            let (whole, rest) = Rows { facts: &facts }.divide(&a, &b);
            let out = if head == "PolynomialQuotient" {
                whole
            } else {
                rest
            };
            Ok(fraction::write(&out, x))
        }
        "PolynomialGCD" | "PolynomialLCM" => common(head, args, &facts),
        "Resultant" => {
            let x = &args[2];
            let (a, b) = (row(&args[0], x)?, row(&args[1], x)?);
            resultant(m, &a, &b)
        }
        "Discriminant" => {
            let x = &args[1];
            let a = row(&args[0], x)?;
            let n = a.len() as i64 - 1;
            ensure!(n > 0, "Discriminant needs a power of {x}");
            let b = row(&diff(&args[0], x), x)?;
            let sign = if n * (n - 1) / 2 % 2 == 0 { 1 } else { -1 };
            let found = int(sign) * resultant(m, &a, &b)? / a.last().unwrap();
            Ok(expand(&tidy(&found, &facts)))
        }
        "TrigExpand" => Ok(on_each(&args[0], &mut |e| expand(&open_angles(e)))),
        "TrigReduce" => Ok(on_each(&args[0], &mut |e| join_waves(e))),
        "InterpolatingPolynomial" => {
            let x = &args[1];
            let points = points(&args[0])?;
            // Each step adds a part that is 0 at every point before it
            let (mut out, mut gone) = (int(0), int(1));
            for (at, y) in &points {
                let [at] = &at[..] else {
                    return Err(uncovered("InterpolatingPolynomial in several letters"));
                };
                let room = tidy(&gone.swap(x, at), &facts);
                ensure!(!room.is_zero(), "Two points share the place {at}");
                let step = tidy(&((y - out.swap(x, at)) / room), &facts);
                out = out + step * &gone;
                gone = gone * (x - at);
            }
            Ok(expand(&out))
        }
        "Fit" | "FindFit" => fit(m, head, args),
        "FunctionDomain" => {
            let bad =
                gaps(&args[0]).ok_or_else(|| anyhow!("{head}: not known for this formula"))?;
            let good = raw("And", bad.iter().map(negate).collect());
            m.apply("Reduce", vec![good, args[1].clone(), sym("Reals")])
        }
        // ArcLength
        _ => {
            let [t, lo, hi] = args[1].args() else {
                bail!("{head} needs {{t, from, to}}")
            };
            // A plain formula stands for its graph
            let parts = if args[0].is("List") {
                args[0].args().to_vec()
            } else {
                vec![t.clone(), args[0].clone()]
            };
            let mut sum = vec![];
            for p in &parts {
                sum.push(pow(diff(p, t), int(2)));
            }
            let speed = m.short(&sqrt(add(sum)), &facts);
            m.apply(
                "Integrate",
                vec![speed, list(vec![t.clone(), lo.clone(), hi.clone()])],
            )
        }
    }
}

// The parts of a product above and below the line
fn halves(e: &Expr) -> [Expr; 2] {
    let (mut top, mut bottom) = (vec![], vec![]);
    for f in e.factors() {
        if let Num(n) = &f {
            top.push(Num(n.numerator().clone().into()));
            bottom.push(Num(n.denominator().clone().into()));
            continue;
        }
        let (b, k) = f.base_power();
        if k.leading_minus() {
            bottom.push(pow(b, -k));
        } else {
            top.push(f);
        }
    }
    [mul(top), mul(bottom)]
}

fn collect(e: &Expr, letters: &[Expr]) -> Option<Expr> {
    let Some((x, rest)) = letters.split_first() else {
        return Some(e.clone());
    };
    let mut out = vec![];
    for (k, c) in poly_in(&expand(e), x)?.iter().enumerate() {
        out.push(mul(vec![collect(c, rest)?, pow(x.clone(), int(k as i64))]));
    }
    Some(add(out))
}

fn apart(e: &Expr, x: &Expr, facts: &Facts) -> Option<Expr> {
    let rows = Rows { facts };
    let f = rows.read(e, x)?;
    let (whole, parts) = rows.pieces(&f)?;
    let mut out = vec![fraction::write(&whole, x)];
    for (top, i, k) in parts {
        let part = &f.parts[i].0;
        // 1/2 over x + 1/2 reads better as 1 over 1 + 2 x
        let mut scale = RBig::ONE;
        for c in part.iter().filter_map(Expr::num) {
            scale = &scale * RBig::from(c.denominator().clone())
                / gcd(&scale, &c.denominator().clone().into());
        }
        let scale = Num(scale);
        let bottom = fraction::write(&part.iter().map(|c| c * &scale).collect(), x);
        let top = fraction::write(&top, x) * pow(scale, int(k as i64));
        out.push(top / pow(bottom, int(k as i64)));
    }
    let out = add(out);
    matches!(is_zero_expr(&(&out - e), facts), Verdict::Proven).then_some(out)
}

fn common(head: &str, args: &[Expr], facts: &Facts) -> Result<Expr> {
    let desk = Desk::new(&args.iter().collect::<Vec<_>>(), facts);
    let mut best: Option<(poly::Poly, RBig)> = None;
    for a in args {
        let f = desk
            .read(a)
            .filter(|f| f.bottom.constant().is_some())
            .ok_or_else(|| anyhow!("{head}: {a} is not a polynomial"))?;
        let part = f.top.scale(&(RBig::ONE / f.bottom.constant().unwrap()));
        ensure!(!part.is_zero(), "{head} with a 0 is not covered here");
        let (p, n) = (part.primitive(), part.number_part());
        best = Some(match best {
            None => (p, n),
            Some((q, k)) => {
                let (g, c) = (poly::gcd(&p, &q), gcd(&n, &k));
                if head == "PolynomialGCD" {
                    (g, c)
                } else {
                    (p.mul(&q).divide(&g).unwrap(), n * k / c)
                }
            }
        });
    }
    let (p, n) = best.unwrap();
    let n = if super::expr::negative(&n) { -n } else { n };
    Ok(desk.write_frac(&desk.read(&(Num(n) * desk.write(&p))).unwrap(), true))
}

// 0 exactly where the two share a root
fn resultant(m: &mut Machine, a: &Row, b: &Row) -> Result<Expr> {
    if a.is_empty() || b.is_empty() {
        return Ok(int(0));
    }
    let (p, q) = (a.len() - 1, b.len() - 1);
    if p + q == 0 {
        return Ok(int(1));
    }
    let mut table = vec![];
    for (row, times) in [(a, q), (b, p)] {
        for shift in 0..times {
            let mut line = vec![int(0); p + q];
            for (k, c) in row.iter().rev().enumerate() {
                line[shift + k] = c.clone();
            }
            table.push(list(line));
        }
    }
    let found = m.apply("Det", vec![list(table)])?;
    Ok(expand(&found))
}

// Sin[a + 2 b] in the sines and cosines of a and b
fn open_angles(e: &Expr) -> Expr {
    e.swap_with(&mut |p| {
        let (sine, cosine, back) = match p.head() {
            "Sin" | "Cos" | "Tan" => ("Sin", "Cos", -1),
            "Sinh" | "Cosh" | "Tanh" => ("Sinh", "Cosh", 1),
            _ => return None,
        };
        let angle = expand(&open_angles(&p.args()[0]));
        let (mut s, mut c) = (int(0), int(1));
        let mut parts = 0;
        for t in angle.terms() {
            let (n, unit) = t.split_number();
            let count = small(&n).filter(|n| (2..=30).contains(&n.abs()));
            let (count, unit) = match count {
                Some(n) if !unit.is_one() => (n.abs(), int(n.signum()) * unit),
                _ => (1, t.clone()),
            };
            for _ in 0..count {
                let (a, b) = (
                    call(sine, vec![unit.clone()]),
                    call(cosine, vec![unit.clone()]),
                );
                (s, c) = (
                    expand(&(&s * &b + &c * &a)),
                    expand(&(&c * &b + int(back) * &s * &a)),
                );
                parts += 1;
            }
        }
        if parts < 2 {
            return Some(call(p.head(), vec![angle]));
        }
        Some(match p.head() {
            "Sin" | "Sinh" => s,
            "Cos" | "Cosh" => c,
            _ => s / c,
        })
    })
}

// Sin[x]^2 as waves of their own: (1 - Cos[2 x])/2
fn join_waves(e: &Expr) -> Expr {
    let half = ratio(1, 2);
    let mut out = vec![];
    for t in expand(e).terms() {
        let mut rest = vec![];
        // Size, angle, and whether it is a sine
        let mut waves = vec![(int(1), int(0), false)];
        for f in t.factors() {
            let (b, k) = f.base_power();
            let sine = b.is("Sin");
            let times = k.whole().filter(|k| (1..=30).contains(k));
            let Some(times) = times.filter(|_| sine || b.is("Cos")) else {
                rest.push(f);
                continue;
            };
            let v = &b.args()[0];
            for _ in 0..times {
                let mut next: Vec<(Expr, Expr, bool)> = vec![];
                for (n, u, was) in &waves {
                    let n = n * &half;
                    // The wave of the angles' sum, then the wave of their gap
                    let sum = if *was && sine { -&n } else { n.clone() };
                    let gap = if sine && !*was { -&n } else { n };
                    let odd = *was != sine;
                    for (mut n, mut angle) in [(sum, expand(&(u + v))), (gap, expand(&(u - v)))] {
                        // Cos[y - x] is Cos[x - y]
                        if angle.terms()[0].leading_minus() {
                            angle = expand(&-angle);
                            n = if odd { -n } else { n };
                        }
                        match next.iter_mut().find(|w| w.1 == angle && w.2 == odd) {
                            Some(w) => w.0 = &w.0 + n,
                            None => next.push((n, angle, odd)),
                        }
                    }
                }
                waves = next;
            }
        }
        for (n, angle, sine) in waves {
            rest.push(n);
            rest.push(call(if sine { "Sin" } else { "Cos" }, vec![angle]));
            out.push(mul(rest.clone()));
            rest.truncate(rest.len() - 2);
        }
    }
    add(out)
}

// Where each point lies, and its height. A list of plain heights starts at 1
fn points(e: &Expr) -> Result<Vec<(Vec<Expr>, Expr)>> {
    ensure!(
        e.is("List") && !e.args().is_empty(),
        "The data needs to be a list of points"
    );
    let mut out = vec![];
    for (i, p) in e.args().iter().enumerate() {
        out.push(match p.args().split_last() {
            Some((y, at)) if p.is("List") && !at.is_empty() => (at.to_vec(), y.clone()),
            _ => (vec![int(i as i64 + 1)], p.clone()),
        });
    }
    let long = out[0].0.len();
    ensure!(
        out.iter().all(|p| p.0.len() == long),
        "The points differ in length"
    );
    Ok(out)
}

// The weights that bring a sum of formulas closest to the data, by the squares of the gaps
fn fit(m: &mut Machine, head: &str, args: &[Expr]) -> Result<Expr> {
    let facts = m.facts.clone();
    let points = points(&args[0])?;
    let vars = letter_list(args.last().unwrap());
    ensure!(
        vars.len() == points[0].0.len(),
        "{head} needs one letter for each input of a point"
    );
    let (mut base, mut parts) = (int(0), vec![]);
    let mut names = vec![];
    if head == "Fit" {
        parts = letter_list(&args[1]);
    } else {
        let mut all = vec![];
        flat_and(&args[2], &mut all);
        // FindFit[data, a x + b, {a, b}, x] is a straight sum when no slope still has a or b in it
        let zero: Vec<(Expr, Expr)> = all.iter().map(|a| (a.clone(), int(0))).collect();
        base = args[1].swap_all(&zero);
        for a in &all {
            let slope = tidy(&diff(&args[1], a), &facts);
            if all.iter().any(|b| slope.has(b)) {
                return Err(uncovered(
                    "FindFit with a letter that is not a plain weight",
                ));
            }
            parts.push(slope);
        }
        names = all;
    }
    let (mut table, mut heights) = (vec![], vec![]);
    for (at, y) in &points {
        let place: Vec<(Expr, Expr)> = vars.iter().cloned().zip(at.iter().cloned()).collect();
        table.push(list(parts.iter().map(|p| p.swap_all(&place)).collect()));
        heights.push(y - base.swap_all(&place));
    }
    let found = m.apply("LeastSquares", vec![list(table), list(heights)])?;
    m.say(format!("{head}: the exact lowest sum of squared gaps."));
    if head == "Fit" {
        return Ok(add(found
            .args()
            .iter()
            .zip(&parts)
            .map(|(n, p)| n * p)
            .collect()));
    }
    Ok(Machine::as_rules(&names, found.args().to_vec()))
}
