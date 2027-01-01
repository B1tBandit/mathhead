use super::{
    calculus::{diff, line},
    corners::settle,
    eval::{flat_and, join},
    expr::{
        Call, Expr, Num, Sym, add, call, expand, int, mul, negate, pow, ratio, raw, small, sym,
        truth,
    },
    gaps::{gaps, never},
    real::{Point, Real},
    reduce,
    search::{Answer, exists, first_piecewise},
    simplify::{Facts, zero_by_rules},
};
use dashu::rational::RBig;
use std::collections::BTreeMap;

// Proves that e is 0 wherever it has a value, where algebra alone does not get there
pub fn always_zero(e: &Expr, facts: &Facts) -> bool {
    // Only the places where every part has a value count
    let mut here = facts.clone();
    for g in gaps(e).unwrap_or_default() {
        here.learn(&negate(&g));
    }
    if by_case(&rewrite(e, &here), &here, 6) {
        return true;
    }
    // The widest range has the most places to start from
    flat(e, &Facts::default()) || flat(e, facts)
}

// Splits on every test and Sign in e, down to parts that algebra can settle
fn by_case(e: &Expr, facts: &Facts, most: u8) -> bool {
    // Each case with what e comes to there. One of them always holds
    let mut cases = vec![];
    if let Some(test) = first_test(e) {
        cases.push((negate(&test), e.swap(&test, &truth(false))));
        cases.push((test.clone(), e.swap(&test, &truth(true))));
    } else if let Some(u) = first_sign(e) {
        let back = expand(&-u);
        let zero = int(0);
        for (side, head, a, b) in [
            (-1, "Less", u, &zero),
            (0, "Equal", u, &zero),
            (1, "Less", &zero, u),
        ] {
            let there = e.swap_with(&mut |p| match (p.head(), p.args()) {
                ("Sign", [v]) if v == u => Some(int(side)),
                ("Sign", [v]) if *v == back => Some(int(-side)),
                ("Abs", [v]) if v == u || *v == back => Some(u * int(side)),
                _ if side == 0 && p == u => Some(int(0)),
                _ => None,
            });
            cases.push((raw(head, vec![a.clone(), b.clone()]), there));
        }
    }
    if most == 0 || cases.is_empty() {
        return zero_by_rules(&rewrite(e, facts), facts, 0);
    }
    cases.iter().all(|(test, there)| {
        let mut here = facts.clone();
        here.learn(test);
        let there = settle(there, &BTreeMap::new(), &here);
        never(test, facts) || by_case(&there, &here, most - 1)
    })
}

fn first_test(e: &Expr) -> Option<Expr> {
    fn first(test: &Expr) -> Option<Expr> {
        match test.head() {
            "And" | "Or" | "Not" => test.args().iter().find_map(first),
            _ => (!test.args().is_empty()).then(|| test.clone()),
        }
    }
    first_piecewise(e)?.args()[0]
        .args()
        .iter()
        .find_map(|pair| first(&pair.args()[1]))
}

fn first_sign(e: &Expr) -> Option<&Expr> {
    if e.is("Sign") {
        return e.args().first();
    }
    e.args().iter().find_map(first_sign)
}

// Another exact form that algebra can go on with. Mod and Ceiling become Floor, and whole parts leave it
fn rewrite(e: &Expr, facts: &Facts) -> Expr {
    let Call(head, args) = e else {
        return e.clone();
    };
    let args: Vec<Expr> = args.iter().map(|a| rewrite(a, facts)).collect();
    let whole = |t: &Expr| is_whole(t, facts);
    match (&**head, &args[..]) {
        ("Mod", [u, m]) if divides(u, m, facts) => int(0),
        ("Mod", [u, m]) => u - m * floor(&(u / m), facts),
        ("Ceiling", [u]) => -floor(&-u, facts),
        ("Floor", [u]) => floor(u, facts),
        ("Abs" | "Sign", [u]) => {
            let mut all = vec![];
            for p in u.factors() {
                let (base, k) = p.base_power();
                all.push(match k.whole() {
                    Some(k) if &**head == "Abs" => pow(call(head, vec![base]), int(k)),
                    Some(k) => pow(call(head, vec![base]), int(2 - k.rem_euclid(2))),
                    None => call(head, vec![p]),
                });
            }
            mul(all)
        }
        ("Sin", [u]) if whole(&(u / sym("Pi"))) => int(0),
        ("Sin" | "Cos" | "Tan", [u]) => {
            // Whole turns change nothing
            let turn = sym("Pi") * int(if &**head == "Tan" { 1 } else { 2 });
            let mut left = expand(u).terms();
            left.retain(|t| !whole(&(t / &turn)));
            call(head, vec![add(left)])
        }
        ("ArcCosh", [u]) if u.is("Cosh") => call("Abs", u.args().to_vec()),
        ("ArcTan", [u]) if u.is("Power") && u.args()[1] == int(-1) => {
            let base = &u.args()[0];
            if facts.is_positive(base) {
                return sym("Pi") / int(2) - call("ArcTan", vec![base.clone()]);
            }
            call(head, args)
        }
        // If[x < y, x, y] is Min[x, y]
        ("Piecewise", [cases, other]) if cases.args().len() == 1 => {
            let pair = cases.args()[0].args();
            let (value, test) = (&pair[0], &pair[1]);
            let sides = test.args();
            if test.is("Less") || test.is("LessEqual") {
                if [value, other] == [&sides[0], &sides[1]] {
                    return call("Min", sides.to_vec());
                }
                if [value, other] == [&sides[1], &sides[0]] {
                    return call("Max", sides.to_vec());
                }
            }
            call(head, args)
        }
        _ => call(head, args),
    }
}

fn floor(u: &Expr, facts: &Facts) -> Expr {
    let (mut whole, mut rest) = (vec![], vec![]);
    for t in expand(u).terms() {
        match &t {
            Num(n) => {
                let down = Num(RBig::from(n.floor()));
                rest.push(&t - &down);
                whole.push(down);
            }
            _ if is_whole(&t, facts) => whole.push(t),
            _ => rest.push(t),
        }
    }
    let rest = add(rest);
    if facts.is_nonneg(&rest) && facts.is_positive(&(int(1) - &rest)) {
        return add(whole);
    }
    // Floor[2 x] is Floor[x] + Floor[x + 1/2]
    let (times, part) = rest.split_number();
    match small(&times).filter(|n| (2..=16).contains(n)) {
        Some(n) => whole.extend((0..n).map(|k| floor(&(&part + ratio(k, n)), facts))),
        None => whole.push(call("Floor", vec![rest])),
    }
    add(whole)
}

pub fn is_whole(e: &Expr, facts: &Facts) -> bool {
    match e {
        Num(n) => n.is_int(),
        Sym(s) => facts.whole.contains(s),
        Call(head, args) => match &**head {
            "Floor" | "Ceiling" | "Round" | "Sign" | "UnitStep" => true,
            "Plus" | "Times" => args.iter().all(|a| is_whole(a, facts)),
            "Power" => args[1].whole().is_some_and(|k| k > 0) && is_whole(&args[0], facts),
            _ => false,
        },
        _ => false,
    }
}

// Is a polynomial in whole letters a multiple of m? It comes round after m, so every remainder is tried
fn divides(value: &Expr, m: &Expr, facts: &Facts) -> bool {
    fn polynomial(e: &Expr, facts: &Facts) -> bool {
        match e {
            Num(n) => n.is_int(),
            Sym(s) => facts.whole.contains(s),
            Call(h, args) if matches!(&**h, "Plus" | "Times") => {
                args.iter().all(|p| polynomial(p, facts))
            }
            Call(h, args) if &**h == "Power" => {
                matches!(args[1].whole(), Some(1..=32)) && polynomial(&args[0], facts)
            }
            _ => false,
        }
    }
    let Some(m @ 2..=64) = m.whole() else {
        return false;
    };
    let letters = value.letters();
    if !polynomial(value, facts) || m.saturating_pow(letters.len() as u32) > 4096 {
        return false;
    }
    for mut row in 0..m.pow(letters.len() as u32) {
        let mut pairs = vec![];
        for name in &letters {
            pairs.push((Sym(name.clone()), int(row % m)));
            row /= m;
        }
        if !call("Mod", vec![value.swap_all(&pairs), int(m)]).is_zero() {
            return false;
        }
    }
    true
}

// Without a jump and with slope 0, a formula is level on a range in one piece. One place then settles it
fn flat(e: &Expr, facts: &Facts) -> bool {
    let letters = e.letters();
    // Plain limits are enough. Leaving out the rest only makes the range wider
    let mut given = facts.clone();
    given.whole.clear();
    given.zero.clear();
    given.not_zero.clear();
    given.above.retain(|f| f.0.letters().is_subset(&letters));
    let level = |l| zero_by_rules(&diff(e, &Sym(l)), &given, 0);
    if letters.is_empty() || !unbroken(e, &given) || !letters.iter().cloned().all(level) {
        return false;
    }
    let (Some(limits), Some(gaps)) = (one_piece(e, &given), gaps(e)) else {
        return false;
    };
    let places = [
        int(0),
        int(1),
        int(-1),
        ratio(1, 2),
        ratio(-1, 2),
        int(2),
        int(-2),
        int(3),
        int(10),
    ];
    for i in 0..3 * places.len() {
        let mut pairs = vec![];
        for (k, l) in letters.iter().enumerate() {
            let place = &places[(i + k * (i / places.len())) % places.len()];
            pairs.push((Sym(l.clone()), place.clone()));
        }
        let mut real = Real::new(400);
        let mut holds = |c: &Expr| real.holds(&c.swap_all(&pairs), &Point::new());
        if limits.iter().all(|c| holds(c) == Some(true))
            && gaps.iter().all(|g| holds(g) == Some(false))
            && zero_by_rules(&e.swap_all(&pairs), &Facts::default(), 0)
        {
            return true;
        }
    }
    false
}

// Does it move without a jump wherever it has a value?
fn unbroken(e: &Expr, facts: &Facts) -> bool {
    let Call(head, args) = e else { return true };
    let fine = match &**head {
        "Plus" | "Times" | "Abs" | "Log" | "Sin" | "Cos" | "Tan" | "ArcSin" | "ArcCos" | "Sinh"
        | "Cosh" | "Tanh" | "ArcSinh" | "ArcCosh" | "ArcTanh" | "Erf" => true,
        "ArcTan" => args.len() == 1,
        "Power" => args[1].letters().is_empty() || facts.is_positive(&args[0]),
        _ => e.letters().is_empty(),
    };
    fine && args.iter().all(|a| unbroken(a, facts))
}

// The limits of the range where e has a value, with their ends. None unless that range is in one piece
fn one_piece(e: &Expr, facts: &Facts) -> Option<Vec<Expr>> {
    let letters = e.letters();
    let mut open = gaps(e)?;
    open.retain(|g| !never(g, facts));
    let mut all = facts.condition();
    if letters.len() == 1 {
        let x = letters.first()?;
        all.extend(open.iter().map(negate));
        let full = join("And", all);
        let range = reduce::ranges(&full, &Sym(x.clone())).or_else(|| {
            let (range, proven) = reduce::curved(&full, x).ok()?;
            proven.then_some(range)
        })?;
        all = vec![];
        flat_and(&range, &mut all);
        all.retain(|c| !c.is_sym("True"));
    } else {
        // Straight limits on several letters leave one piece, as long as there is no gap in it
        let straight = |f: &Expr| {
            let slope = |l| line(f, &Sym(l)).is_some_and(|s| s.letters().is_empty());
            f.letters().into_iter().all(slope)
        };
        let clear = || {
            let any = join("Or", open);
            any.is_sym("False") || matches!(exists(&any, facts, 1.0), Ok(Answer::No(_)))
        };
        if !facts.above.iter().all(|f| straight(&f.0)) || !clear() {
            return None;
        }
    }
    let soft = |c: &Expr| raw("LessEqual", c.args().to_vec());
    let plain = all.iter().all(|c| c.is("Less") || c.is("LessEqual"));
    plain.then(|| all.iter().map(soft).collect())
}
