use super::{
    calculus::poly_in,
    eval::{Machine, flat_and, sign_of, uncovered},
    expr::{Expr, add, call, exp, expand, int, list, mul, pow, ratio, raw, sqrt, sym, truth},
    simplify::{Facts, simplify},
    sum,
};
use anyhow::{Result, anyhow, bail, ensure};

const FAMILIES: [&str; 8] = [
    "NormalDistribution",
    "UniformDistribution",
    "ExponentialDistribution",
    "BinomialDistribution",
    "BernoulliDistribution",
    "PoissonDistribution",
    "GeometricDistribution",
    "DiscreteUniformDistribution",
];

// A random number of a known kind
struct Law {
    // Its chance of being x, or how dense it lies there
    at: Expr,
    // Its chance of being x or less, where one formula gives it
    below: Option<Expr>,
    lo: Expr,
    hi: Expr,
    // It only lands on whole numbers
    steps: bool,
    mean: Expr,
    variance: Expr,
    // The average of x (x - 1) ... with this many parts, where that is short
    falling: Option<Box<dyn Fn(i64) -> Expr>>,
}

// Chances and averages of random numbers
pub fn apply(m: &mut Machine, head: &str, args: &[Expr]) -> Option<Result<Expr>> {
    if FAMILIES.contains(&head) {
        return Some(Ok(raw(head, args.to_vec())));
    }
    let of_one = matches!(head, "Mean" | "Variance" | "StandardDeviation" | "Median")
        && FAMILIES.contains(&args[0].head());
    let known = [
        "PDF",
        "CDF",
        "SurvivalFunction",
        "InverseCDF",
        "Quantile",
        "Probability",
        "NProbability",
        "Expectation",
        "NExpectation",
    ];
    (of_one || known.contains(&head)).then(|| run(m, head, args))
}

fn law(m: &mut Machine, d: &Expr, x: &Expr) -> Result<Law> {
    let (zero, one, endless) = (int(0), int(1), sym("Infinity"));
    let ends = |e: Option<&Expr>, from: Expr, to: Expr| match e.map(Expr::args) {
        None => Ok((from, to)),
        Some([a, b]) => Ok((a.clone(), b.clone())),
        _ => Err(anyhow!("{} needs {{low, high}}", d.head())),
    };
    let mut needs = vec![];
    let above = |a: &Expr, b: &Expr| raw("Less", vec![a.clone(), b.clone()]);
    let from = |a: &Expr, b: &Expr| raw("LessEqual", vec![a.clone(), b.clone()]);
    let out = match (d.head(), d.args()) {
        ("NormalDistribution", a) => {
            let (mean, wide) = match a {
                [] => (zero.clone(), one.clone()),
                [mean, wide] => (mean.clone(), wide.clone()),
                _ => bail!("NormalDistribution needs a mean and a standard deviation"),
            };
            needs.push(above(&zero, &wide));
            let z = (x - &mean) / &wide;
            let part = call("Erf", vec![&z / sqrt(int(2))]);
            Law {
                at: exp(-pow(z, int(2)) / int(2)) / (&wide * sqrt(int(2) * sym("Pi"))),
                below: Some((&one + part) / int(2)),
                lo: -&endless,
                hi: endless,
                steps: false,
                variance: pow(wide, int(2)),
                mean,
                falling: None,
            }
        }
        ("UniformDistribution", a) => {
            let (lo, hi) = ends(a.first(), zero.clone(), one.clone())?;
            needs.push(above(&lo, &hi));
            let long = &hi - &lo;
            Law {
                at: &one / &long,
                below: Some((x - &lo) / &long),
                mean: (&lo + &hi) / int(2),
                variance: pow(long, int(2)) / int(12),
                steps: false,
                lo,
                hi,
                falling: None,
            }
        }
        ("ExponentialDistribution", [rate]) => {
            needs.push(above(&zero, rate));
            Law {
                at: rate * exp(-rate * x),
                below: Some(&one - exp(-rate * x)),
                lo: zero,
                hi: endless,
                steps: false,
                mean: &one / rate,
                variance: pow(rate.clone(), int(-2)),
                falling: None,
            }
        }
        ("BinomialDistribution" | "BernoulliDistribution", a) => {
            let (n, p) = match a {
                [n, p] => (n.clone(), p),
                [p] => (one.clone(), p),
                _ => bail!("{} needs a count and a chance", d.head()),
            };
            if n.letters().is_empty() {
                let count = n.whole().is_some_and(|n| (0..=100_000).contains(&n));
                ensure!(count, "{} needs a count of tries, not {n}", d.head());
            } else {
                needs.push(from(&zero, &n));
            }
            needs.extend([from(&zero, p), from(p, &one)]);
            let miss = &one - p;
            // With a certain outcome the support is a single point, including at the quantile endpoints.
            let certain = p.is_zero() || p.is_one() || n.is_zero();
            let mean = &n * p;
            // 0^0 stands for 1 here
            let share = |b: &Expr, k: Expr| {
                if b.is_zero() {
                    raw(
                        "Piecewise",
                        vec![
                            list(vec![list(vec![int(1), raw("Equal", vec![k, int(0)])])]),
                            int(0),
                        ],
                    )
                } else {
                    pow(b.clone(), k)
                }
            };
            let (count, hit) = (n.clone(), p.clone());
            Law {
                falling: Some(Box::new(move |k| {
                    if k == 0 {
                        return int(1);
                    }
                    let mut parts = vec![pow(hit.clone(), int(k))];
                    parts.extend((0..k).map(|i| &count - int(i)));
                    mul(parts)
                })),
                at: call("Binomial", vec![n.clone(), x.clone()])
                    * share(p, x.clone())
                    * share(&miss, &n - x),
                below: None,
                lo: if certain { mean.clone() } else { zero },
                hi: if certain { mean.clone() } else { n },
                steps: true,
                variance: &mean * miss,
                mean,
            }
        }
        ("PoissonDistribution", [mean]) => {
            needs.push(above(&zero, mean));
            let each = mean.clone();
            Law {
                falling: Some(Box::new(move |k| pow(each.clone(), int(k)))),
                at: pow(mean.clone(), x.clone()) * exp(-mean) / call("Factorial", vec![x.clone()]),
                below: None,
                lo: zero,
                hi: endless,
                steps: true,
                mean: mean.clone(),
                variance: mean.clone(),
            }
        }
        ("GeometricDistribution", [p]) => {
            needs.extend([above(&zero, p), above(p, &one)]);
            let miss = &one - p;
            let odds = &miss / p;
            Law {
                falling: Some(Box::new(move |k| {
                    call("Factorial", vec![int(k)]) * pow(odds.clone(), int(k))
                })),
                at: p * pow(miss.clone(), x.clone()),
                below: Some(&one - pow(miss.clone(), x + &one)),
                lo: zero,
                hi: endless,
                steps: true,
                mean: &miss / p,
                variance: miss / pow(p.clone(), int(2)),
            }
        }
        ("DiscreteUniformDistribution", [range]) => {
            let (lo, hi) = ends(Some(range), zero, one.clone())?;
            ensure!(
                lo.whole().is_some() && hi.whole().is_some(),
                "DiscreteUniformDistribution needs two plain whole numbers"
            );
            needs.push(from(&lo, &hi));
            let count = &hi - &lo + &one;
            Law {
                at: &one / &count,
                below: Some((x - &lo + &one) / &count),
                mean: (&lo + &hi) / int(2),
                variance: (pow(count, int(2)) - one) / int(12),
                steps: true,
                lo,
                hi,
                falling: None,
            }
        }
        _ => return Err(uncovered(&format!("{d} as a distribution"))),
    };
    for n in needs {
        let known = m.run(&n)?;
        ensure!(!known.is_sym("False"), "{} needs {n}", d.head());
        if !known.is_sym("True") {
            m.say(format!("{} takes {n} as given.", d.head()));
            m.facts.learn(&n);
        }
    }
    Ok(out)
}

fn run(m: &mut Machine, head: &str, args: &[Expr]) -> Result<Expr> {
    // What the inputs have to be is only given while this one is worked out
    let old = m.facts.clone();
    let out = work(m, head, args);
    m.facts = old;
    out
}

fn work(m: &mut Machine, head: &str, args: &[Expr]) -> Result<Expr> {
    let x = sym("x$");
    if let Some(plain) = head.strip_prefix('N') {
        // A number can often be had where an exact form cannot
        let exact = work(m, plain, args);
        return match (exact, plain) {
            (Ok(e), _) => m.numeric(&e, 17),
            (Err(why), "Expectation") => {
                let (f, x, d) = drawn(args)?;
                let law = law(m, &d, &x)?;
                let whole = average(m, &f, law, x)?;
                m.run(&raw("N", vec![whole])).map_err(|_| why)
            }
            (Err(why), _) => Err(why),
        };
    }
    match head {
        "Mean" => Ok(law(m, &args[0], &x)?.mean),
        "Variance" => Ok(law(m, &args[0], &x)?.variance),
        "StandardDeviation" => {
            let v = sqrt(law(m, &args[0], &x)?.variance);
            Ok(simplify(&v, &m.facts))
        }
        "PDF" => {
            let law = law(m, &args[0], &args[1])?;
            let to = &args[1];
            let inside = m.run(&within(to, &law))?;
            let plain = to.letters().is_empty();
            if inside.is_sym("False") || law.steps && plain && to.whole().is_none() {
                return Ok(int(0));
            }
            if law.steps && !plain {
                m.say(format!("PDF: for whole {to}."));
            }
            m.run(&raw(
                "Piecewise",
                vec![list(vec![list(vec![law.at, inside])]), int(0)],
            ))
        }
        "CDF" | "SurvivalFunction" => {
            let law = law(m, &args[0], &x)?;
            let p = up_to(m, &law, &x, &args[1])?;
            Ok(if head == "CDF" {
                p
            } else {
                simplify(&(int(1) - p), &m.facts)
            })
        }
        "Median" => work(m, "Quantile", &[args[0].clone(), ratio(1, 2)]),
        "InverseCDF" | "Quantile" => {
            let law = law(m, &args[0], &x)?;
            place(m, &law, &x, &args[1])
        }
        "Probability" => {
            let (test, x, d) = drawn(args)?;
            let law = law(m, &d, &x)?;
            let Some((test, given)) = conditioned(&test) else {
                return chance(m, &law, &x, &test);
            };
            let share = share(m, &law, &x, &given)?;
            let both = chance(m, &law, &x, &raw("And", vec![test, given]))?;
            Ok(m.short(&(both / share), &m.facts))
        }
        // Expectation
        _ => {
            let (f, x, d) = drawn(args)?;
            let law = law(m, &d, &x)?;
            let whole = average(m, &f, law, x)?;
            m.run(&whole)
        }
    }
}

// The sum or integral that gives the average of f
fn average(m: &mut Machine, f: &Expr, law: Law, x: Expr) -> Result<Expr> {
    let kind = if law.steps { "Sum" } else { "Integrate" };
    let Some((f, given)) = conditioned(f) else {
        if let Some(falling) = &law.falling
            && let Some(c) = poly_in(&expand(f), &x)
        {
            let parts = sum::falling(c).into_iter().enumerate();
            return Ok(add(parts.map(|(n, s)| s * falling(n as i64)).collect()));
        }
        return Ok(raw(kind, vec![f * law.at, list(vec![x, law.lo, law.hi])]));
    };
    let share = share(m, &law, &x, &given)?;
    let f = f * call("Boole", vec![given]) * law.at;
    Ok(raw(kind, vec![f, list(vec![x, law.lo, law.hi])]) / share)
}

// Splits a \[Conditioned] b
fn conditioned(e: &Expr) -> Option<(Expr, Expr)> {
    let [a, b] = e.args() else { return None };
    e.is("Conditioned").then(|| (a.clone(), b.clone()))
}

// The chance of the condition itself
fn share(m: &mut Machine, law: &Law, x: &Expr, given: &Expr) -> Result<Expr> {
    let out = chance(m, law, x, given)?;
    ensure!(!out.is_zero(), "{given} never happens");
    Ok(out)
}

// Reads what is asked, the letter and what it is drawn from
fn drawn(args: &[Expr]) -> Result<(Expr, Expr, Expr)> {
    let from = &args[1];
    let one = if from.is("List") && from.args().len() == 1 {
        &from.args()[0]
    } else {
        from
    };
    if !one.is("Distributed") || !one.args()[0].is_sym(&one.args()[0].to_string()) {
        return Err(uncovered(
            "More than one random number, or one that is not written as x \\[Distributed] NormalDistribution[0, 1],",
        ));
    }
    Ok((
        args[0].clone(),
        one.args()[0].clone(),
        one.args()[1].clone(),
    ))
}

fn within(x: &Expr, law: &Law) -> Expr {
    let mut parts = vec![];
    if !law.lo.infinite() {
        parts.push(raw("LessEqual", vec![law.lo.clone(), x.clone()]));
    }
    if !law.hi.infinite() {
        parts.push(raw("LessEqual", vec![x.clone(), law.hi.clone()]));
    }
    match parts.len() {
        0 => truth(true),
        1 => parts.pop().unwrap(),
        _ => raw("And", parts),
    }
}

// The chance of landing at this place or below it
fn up_to(m: &mut Machine, law: &Law, x: &Expr, to: &Expr) -> Result<Expr> {
    if to.infinite() {
        return Ok(int(i64::from(!to.leading_minus())));
    }
    // Between two whole numbers it is what it was at the lower one
    let to = if law.steps {
        m.run(&raw("Floor", vec![to.clone()]))?
    } else {
        to.clone()
    };
    let mut inside = true;
    for (end, out, way) in [(&law.lo, 0, -1), (&law.hi, 1, 1)] {
        if end.infinite() {
            continue;
        }
        let (low, high) = m.facts.sign(&(&to - end));
        if (low, high) == (way, way) {
            return Ok(int(out));
        }
        inside &= if way < 0 { low >= 0 } else { high <= 0 };
    }
    let Some(below) = &law.below else {
        let last = to.whole().filter(|n| *n <= 20_000);
        let last = last.ok_or_else(|| uncovered("This chance up to a letter"))?;
        let mut parts = vec![];
        let first = law
            .lo
            .whole()
            .ok_or_else(|| uncovered("A symbolic lower limit"))?;
        for k in first..=last {
            parts.push(m.run(&law.at.swap(x, &int(k)))?);
        }
        return Ok(simplify(&add(parts), &m.facts));
    };
    let p = below.swap(x, &to);
    if inside {
        return Ok(m.short(&p, &m.facts));
    }
    let mut cases = vec![list(vec![p, within(&to, law)])];
    if !law.hi.infinite() {
        cases.push(list(vec![int(1), raw("Less", vec![law.hi.clone(), to])]));
    }
    m.run(&raw("Piecewise", vec![list(cases), int(0)]))
}

// The chance that a condition on x holds
fn chance(m: &mut Machine, law: &Law, x: &Expr, test: &Expr) -> Result<Expr> {
    // With a short list of places, ask at each one
    if law.steps
        && let (Some(a), Some(b)) = (law.lo.whole(), law.hi.whole())
        && b - a <= 20_000
    {
        let mut parts = vec![];
        for k in a..=b {
            let yes = m.run(&test.swap(x, &int(k)))?;
            if yes.is_sym("True") {
                parts.push(m.run(&law.at.swap(x, &int(k)))?);
            } else {
                ensure!(yes.is_sym("False"), "Whether {yes} holds is not known");
            }
        }
        return Ok(simplify(&add(parts), &m.facts));
    }
    let mut parts = vec![];
    for piece in pieces(m, law, x, test)? {
        let mut ends = [law.lo.clone(), law.hi.clone()];
        // On whole numbers, x < 3 ends at 2 and x > 3 starts at 4
        let mut open = [false; 2];
        for c in &piece {
            let [a, b] = c.args() else { unreachable!() };
            if c.is("Equal") {
                (ends, open) = ([b.clone(), b.clone()], [false; 2]);
            } else {
                let side = usize::from(a == x);
                ends[side] = if side == 1 { b.clone() } else { a.clone() };
                open[side] = c.is("Less");
            }
        }
        let [lo, hi] = ends;
        if !law.steps {
            let (a, b) = (up_to(m, law, x, &lo)?, up_to(m, law, x, &hi)?);
            parts.push(b - a);
            continue;
        }
        // The last place before the piece, and the last one in it
        let ceiling = |e: Expr| raw("Ceiling", vec![e]);
        let floor = |e: Expr| raw("Floor", vec![e]);
        let first = if open[0] {
            floor(lo)
        } else {
            ceiling(lo) - int(1)
        };
        let last = if hi.infinite() {
            hi
        } else if open[1] {
            ceiling(hi) - int(1)
        } else {
            floor(hi)
        };
        let first = m.run(&first)?;
        let a = up_to(m, law, x, &first)?;
        if last == floor(law.hi.clone()) {
            parts.push(int(1) - a);
            continue;
        }
        let last = m.run(&last)?;
        if first != last {
            parts.push(up_to(m, law, x, &last)? - a);
        }
    }
    Ok(m.short(&add(parts), &m.facts))
}

// The stretches of x where the condition holds, each with at most one limit on either side
fn pieces(m: &mut Machine, law: &Law, x: &Expr, test: &Expr) -> Result<Vec<Vec<Expr>>> {
    let mut all = vec![];
    flat_and(test, &mut all);
    let side = |c: &Expr| {
        let plain = c.is("Less") || c.is("LessEqual");
        let [a, b] = c.args() else { return None };
        match (a == x, b == x) {
            (true, false) if plain && !b.has(x) => Some(1),
            (false, true) if plain && !a.has(x) => Some(0),
            _ => None,
        }
    };
    let sides: Option<Vec<usize>> = all.iter().map(side).collect();
    // x > a with a letter a needs no solving
    let alone = test.letters().len() < 2;
    if let Some(s) = sides
        && s.len() <= 2
        && (s.len() < 2 || s[0] != s[1])
        && !alone
    {
        if s.len() == 2 {
            m.say("Probability: takes the lower limit as below the upper one.".into());
        }
        return Ok(vec![all]);
    }
    // Ends with a letter in them are looked at once the test is solved
    let plain = law.lo.letters().is_empty() && law.hi.letters().is_empty();
    let whole = if plain {
        raw("And", vec![test.clone(), within(x, law)])
    } else {
        test.clone()
    };
    // What is given about the letters of the law says nothing about x
    let old = m.facts.clone();
    if alone {
        m.facts = Facts::default();
    }
    let region = m.apply("Reduce", vec![whole, x.clone(), sym("Reals")]);
    m.facts = old;
    let region = region?;
    if region.is_sym("False") {
        return Ok(vec![]);
    }
    if region.is_sym("True") {
        return Ok(vec![vec![]]);
    }
    let parts = if region.is("Or") {
        region.args().to_vec()
    } else {
        vec![region]
    };
    let mut out = vec![];
    for p in parts {
        let mut piece = vec![];
        flat_and(&p, &mut piece);
        // One single place has no share of a smooth spread
        if law.steps || !piece[0].is("Equal") {
            out.push(piece);
        }
    }
    Ok(out)
}

// The lowest place with at least this share at it or below
fn place(m: &mut Machine, law: &Law, x: &Expr, share: &Expr) -> Result<Expr> {
    let plain = share.letters().is_empty();
    if plain {
        let inside = sign_of(share) != Some(-1) && sign_of(&(share - int(1))) != Some(1);
        ensure!(inside, "A share lies between 0 and 1, not at {share}");
        if share.is_zero() {
            return Ok(law.lo.clone());
        }
        if share.is_one() {
            return Ok(law.hi.clone());
        }
    }
    if law.steps {
        ensure!(plain, "Give the share as a plain number");
        if law.lo == law.hi {
            return Ok(law.lo.clone());
        }
        let mut sum = int(0);
        for k in law.lo.whole().unwrap().. {
            ensure!(k < 20_000, "That place lies too far out to count up to");
            sum = simplify(&(sum + m.run(&law.at.swap(x, &int(k)))?), &m.facts);
            let gap = sign_of(&(&sum - share)).ok_or_else(|| anyhow!("Not settled near {k}"))?;
            if gap >= 0 {
                return Ok(int(k));
            }
        }
    }
    let below = law.below.clone().unwrap();
    // Each of these only rises, so it has one place for each share
    let inside = raw(
        "And",
        vec![
            raw("Less", vec![int(0), share.clone()]),
            raw("Less", vec![share.clone(), int(1)]),
        ],
    );
    let equal = raw("Equal", vec![below, share.clone()]);
    let mut all = vec![equal];
    if !plain {
        all.push(inside);
    }
    let found = m.apply("Solve", vec![raw("And", all), x.clone()])?;
    match found.args() {
        [one] => Ok(one.args()[0].args()[1].clone()),
        _ => bail!("No single place was found"),
    }
}
