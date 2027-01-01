use super::{
    eval::{join, sign_of},
    expr::{Call, Expr, Num, call, int, is_whole, list, negate, negative, positive, raw, truth},
    simplify::Facts,
};

// Keep the original operation when cancellation would erase a restriction on an input.
// Internal algebra can still cancel terms once the caller has recorded the domain.
pub fn evaluate(head: &str, args: Vec<Expr>) -> Expr {
    let original = match head {
        // One flat product reads better than a product in a product
        "Times" => raw(head, args.iter().flat_map(|a| a.factors()).collect()),
        "Exp" => raw("Power", vec![super::expr::sym("E"), args[0].clone()]),
        "Sqrt" => raw("Power", vec![args[0].clone(), super::expr::ratio(1, 2)]),
        _ => raw(head, args),
    };
    let result = call(original.head(), original.args().to_vec());
    if original != result && gaps(&original).is_none() {
        return attach(original.args(), result);
    }
    preserve(original, result)
}

// A result that hides where a part has no value gets that part back, times 0
pub fn attach(from: &[Expr], out: Expr) -> Expr {
    if out.is("List") {
        let each = out.args().iter().map(|a| attach(from, a.clone()));
        return list(each.collect());
    }
    let mut parts = vec![];
    from.iter().for_each(|a| holes(a, &mut parts));
    let mut sum = if out.is_zero() {
        vec![]
    } else {
        vec![out.clone()]
    };
    for p in parts.iter().filter(|p| loses_domain(p, &out)) {
        let mut product = vec![int(0)];
        product.extend(p.factors());
        sum.push(raw("Times", product));
    }
    match sum.len() {
        0 => out,
        1 => sum.remove(0),
        _ => raw("Plus", sum),
    }
}

// The smallest parts that lack a value somewhere, such as 1/x
fn holes(e: &Expr, out: &mut Vec<Expr>) {
    // A choice only needs the selected branch. A parent can also add a gap,
    // as 1/Log[x] does at 1 on top of the gap in Log[x] at and below 0.
    if let Some(open) = gaps(e) {
        if open.is_empty() {
            return;
        }
        let inherited: Vec<_> = e.args().iter().filter_map(gaps).flatten().collect();
        if e.is("Piecewise") || e.is("If") || open.iter().any(|g| !inherited.contains(g)) {
            if !out.contains(e) {
                out.push(e.clone());
            }
            return;
        }
    }
    e.args().iter().for_each(|a| holes(a, out));
}

pub fn preserve(original: Expr, result: Expr) -> Expr {
    if loses_domain(&original, &result) {
        original
    } else {
        result
    }
}

pub fn loses_domain(original: &Expr, result: &Expr) -> bool {
    if original == result || result.undefined() || result.infinite() {
        return false;
    }
    if let Some(before) = gaps(original)
        && !before.is_empty()
        && let Some(after) = gaps(result)
        && before.iter().any(|g| {
            if after.contains(g) || never(g, &Facts::default()) {
                return false;
            }
            // A change such as 1/(x+1)^2 to (x+1)^-2 names the same excluded root.
            let mut cases = after.clone();
            cases.push(negate(g));
            let covered = join("Or", cases);
            let names = covered.letters();
            names.len() != 1
                || super::reduce::always(
                    &covered,
                    &super::expr::Sym(names.first().unwrap().clone()),
                ) != Some(true)
        })
    {
        return true;
    }
    false
}

// Where a formula has no value, such as x == 0 for 1/x. None if a function in it is not known here
pub fn gaps(e: &Expr) -> Option<Vec<Expr>> {
    let Call(head, args) = e else {
        return Some(if e.undefined() {
            vec![truth(true)]
        } else {
            vec![]
        });
    };
    let mut out = vec![];
    if &**head == "If" && args.len() == 3 {
        let pair = list(vec![args[1].clone(), args[0].clone()]);
        return gaps(&raw("Piecewise", vec![list(vec![pair]), args[2].clone()]));
    }
    if &**head == "Piecewise" {
        // Only the case in use needs a value
        let mut before = vec![];
        let with = |before: &[Expr], g: Expr| {
            let mut all = before.to_vec();
            all.push(g);
            join("And", all)
        };
        for pair in args[0].args() {
            let when = &pair.args()[1];
            for g in gaps(when)? {
                out.push(with(&before, g));
            }
            for g in gaps(&pair.args()[0])? {
                out.push(with(&before, raw("And", vec![when.clone(), g])));
            }
            before.push(negate(when));
        }
        for g in args.get(1).map_or(Some(vec![]), gaps)? {
            out.push(with(&before, g));
        }
        return Some(out);
    }
    if matches!(&**head, "And" | "Or") {
        // A part without a value only counts where no other part settles it
        for (i, a) in args.iter().enumerate() {
            for g in gaps(a)? {
                let mut all = vec![g];
                for (_, b) in args.iter().enumerate().filter(|(j, _)| *j != i) {
                    let mut open = gaps(b)?;
                    open.push(if &**head == "And" {
                        b.clone()
                    } else {
                        negate(b)
                    });
                    all.push(join("Or", open));
                }
                out.push(join("And", all));
            }
        }
        return Some(out);
    }
    for a in args {
        out.extend(gaps(a)?);
    }
    let Some(u) = args.first() else {
        return Some(out);
    };
    let is = |head: &str, a: &Expr, b: i64| raw(head, vec![a.clone(), int(b)]);
    match &**head {
        "Power" => match &args[1] {
            _ if positive(u) => {}
            Num(n) if is_whole(n) => {
                if negative(n) || n.is_zero() {
                    zeros(u, &mut out);
                }
            }
            Num(n) => out.push(is(if negative(n) { "LessEqual" } else { "Less" }, u, 0)),
            k => {
                let below = is("Less", u, 0);
                // A constant expression can be whole too, such as Sin[1]^2 + Cos[1]^2.
                let whole = call("Floor", vec![k.clone()]);
                let fractional = raw("Unequal", vec![whole, k.clone()]);
                match k
                    .letters()
                    .is_empty()
                    .then(|| constant_test(&fractional))
                    .flatten()
                {
                    Some(true) => out.push(below),
                    Some(false) => {}
                    None => out.push(raw("And", vec![below, fractional])),
                }
                out.push(raw("And", vec![is("Equal", u, 0), is("LessEqual", k, 0)]));
            }
        },
        "Log" => {
            out.push(is("LessEqual", u, 0));
            if let [base, argument] = &args[..] {
                out.push(is("Equal", base, 1));
                out.push(is("LessEqual", argument, 0));
            }
        }
        "Zeta" => out.push(is("Equal", u, 1)),
        "Binomial" if !args[1].num().is_some_and(is_whole) && !positive(u) => {
            // The pole in Gamma[n + 1] cancels for whole k.
            let k = &args[1];
            let floor = |v: &Expr| call("Floor", vec![v.clone()]);
            out.push(raw(
                "And",
                vec![
                    is("Less", u, 0),
                    raw("Equal", vec![floor(u), u.clone()]),
                    raw("Unequal", vec![floor(k), k.clone()]),
                ],
            ));
        }
        "Binomial" => {}
        "Tan" => out.push(is("Equal", &call("Cos", vec![u.clone()]), 0)),
        "ArcSin" | "ArcCos" => {
            out.push(is("Less", u, -1));
            out.push(raw("Less", vec![int(1), u.clone()]));
        }
        "ArcTanh" => {
            out.push(is("LessEqual", u, -1));
            out.push(raw("LessEqual", vec![int(1), u.clone()]));
        }
        "ArcCosh" => out.push(is("Less", u, 1)),
        "HeavisideTheta" => out.push(is("Equal", u, 0)),
        // None at 0, -1, -2 and so on
        "Gamma" | "Factorial" => {
            let u = if &**head == "Gamma" {
                u.clone()
            } else {
                u + int(1)
            };
            let whole = raw("Equal", vec![call("Floor", vec![u.clone()]), u.clone()]);
            out.push(raw("And", vec![is("LessEqual", &u, 0), whole]));
        }
        "ArcTan" if args.len() == 2 => out.push(raw(
            "And",
            vec![is("Equal", u, 0), is("Equal", &args[1], 0)],
        )),
        "Mod" if args.len() == 2 => out.push(is("Equal", &args[1], 0)),
        "Plus" | "Times" | "Max" | "Min" | "Abs" | "Sign" | "Floor" | "Ceiling" | "Round"
        | "UnitStep" | "Sin" | "Cos" | "ArcTan" | "Sinh" | "Cosh" | "Tanh" | "ArcSinh" | "Erf"
        | "Root" => {}
        "Less" | "LessEqual" | "Equal" | "Unequal" | "And" | "Or" | "Not" | "Implies"
        | "Element" | "List" => {}
        _ => return None,
    }
    // Plain numbers settle at once. One without a value, such as ArcCos[3], leaves the whole without one
    let mut open = vec![];
    for g in out {
        if g.letters().is_empty() {
            match constant_test(&g) {
                Some(true) => return Some(vec![truth(true)]),
                Some(false) => continue,
                None => {}
            }
        }
        open.push(g);
    }
    Some(open)
}

// A fixed divisor can be smaller than any tolerance used for a numerical root.
pub fn constant_test(g: &Expr) -> Option<bool> {
    match g.head() {
        "And" | "Or" => {
            let end = g.is("Or");
            let mut answer = Some(!end);
            for a in g.args() {
                match constant_test(a) {
                    Some(v) if v == end => return Some(end),
                    None => answer = None,
                    _ => {}
                }
            }
            answer
        }
        "Equal" | "Unequal" | "Less" | "LessEqual" => {
            let sign = sign_of(&(&g.args()[1] - &g.args()[0]))?;
            Some(match g.head() {
                "Equal" => sign == 0,
                "Unequal" => sign != 0,
                "Less" => sign > 0,
                _ => sign >= 0,
            })
        }
        _ if g.is_sym("True") => Some(true),
        _ if g.is_sym("False") => Some(false),
        _ => None,
    }
}

// Where e is 0. A product is 0 where one of its parts is
fn zeros(e: &Expr, out: &mut Vec<Expr>) {
    let above = |k: &Expr| k.num().is_some_and(|k| !negative(k) && !k.is_zero());
    match (e.head(), e.args()) {
        ("Times", all) => all.iter().for_each(|a| zeros(a, out)),
        ("Abs", [a]) => zeros(a, out),
        ("Log", [a]) => out.push(raw("Equal", vec![a.clone(), int(1)])),
        ("Plus", [Num(n), term]) => {
            // A multiple of Exp[u] - 1 vanishes exactly where u does.
            let (scale, power) = term.split_number();
            if scale == -n && power.is("Power") && power.args()[0].is_sym("E") {
                zeros(&power.args()[1], out);
            } else {
                out.push(raw("Equal", vec![e.clone(), int(0)]));
            }
        }
        ("Power", [a, k]) if above(k) => zeros(a, out),
        _ => out.push(raw("Equal", vec![e.clone(), int(0)])),
    }
}

// Below 0, x^y only has a value at whole y, which leaves no curve to follow. Says so for the first power that is bad
pub fn patchy(e: &Expr, bad: &dyn Fn(&Expr) -> bool) -> Option<String> {
    if e.is("Power") && !e.args()[1].letters().is_empty() && bad(e) {
        let (b, k) = (&e.args()[0], &e.args()[1]);
        return Some(if b.letters().is_empty() {
            format!(
                "{e} only has a value where {k} is whole, and whole numbers are not covered here"
            )
        } else {
            format!(
                "Where {b} is below 0, {e} only has a value at whole {k}, which is not covered here. Limit {b} to 0 and above"
            )
        });
    }
    e.args().iter().find_map(|a| patchy(a, bad))
}

// Do the facts let the base of this power go below 0?
pub fn may_dip(power: &Expr, facts: &Facts) -> bool {
    !never(&raw("Less", vec![power.args()[0].clone(), int(0)]), facts)
}

// Do the facts rule this out?
pub fn never(e: &Expr, facts: &Facts) -> bool {
    let sign = |head: &str| {
        let s = facts.sign(&(&e.args()[1] - &e.args()[0]));
        match head {
            "Equal" => facts.is_not_zero(&(&e.args()[1] - &e.args()[0])),
            "Less" => s.1 <= 0,
            _ => s.1 < 0,
        }
    };
    match e.head() {
        // x == y never holds next to x != y
        "And" => e.args().iter().any(|a| {
            let mut rest = facts.clone();
            e.args()
                .iter()
                .filter(|b| *b != a)
                .for_each(|b| rest.learn(b));
            never(a, &rest)
        }),
        "Or" => e.args().iter().all(|a| never(a, facts)),
        "Equal" | "Less" | "LessEqual" => sign(e.head()),
        _ => e.is_sym("False"),
    }
}

// A claim along with everything it needs to have a value
pub fn with_needs(e: &Expr) -> Option<Expr> {
    needs(e, &Facts::default().with(e))
}

fn needs(e: &Expr, facts: &Facts) -> Option<Expr> {
    Some(match e.head() {
        "And" | "Or" => {
            let mut all = vec![];
            for a in e.args() {
                all.push(needs(a, facts)?);
            }
            join(e.head(), all)
        }
        "Not" | "Implies" => {
            let open = negate(&negate(e));
            if open.is("Not") {
                return None;
            }
            needs(&open, facts)?
        }
        _ => {
            let mut all = vec![e.clone()];
            let open = gaps(e)?.into_iter().filter(|g| !never(g, facts));
            all.extend(open.map(|g| negate(&g)));
            join("And", all)
        }
    })
}

// Where a claim does not hold because a side has no value. As in Wolfram, such a side counts as a failure
pub fn fails_by_gap(e: &Expr) -> Option<Expr> {
    Some(match e.head() {
        "And" => {
            let mut any = vec![];
            for a in e.args() {
                any.push(fails_by_gap(a)?);
            }
            join("Or", any)
        }
        "Or" => {
            // One part has no value and every other part fails too, for whatever reason
            let mut any = vec![];
            for (i, a) in e.args().iter().enumerate() {
                let mut all = vec![fails_by_gap(a)?];
                for (j, b) in e.args().iter().enumerate() {
                    if i != j {
                        all.push(join("Or", vec![negate(b), fails_by_gap(b)?]));
                    }
                }
                any.push(join("And", all));
            }
            join("Or", any)
        }
        "Not" | "Implies" => {
            let open = negate(&negate(e));
            if open.is("Not") {
                return None;
            }
            fails_by_gap(&open)?
        }
        _ => join("Or", gaps(e)?),
    })
}

// Abs, Max and the like as separate cases, which exact root counts can follow
pub fn by_cases(e: &Expr) -> Expr {
    let either = |a: Expr, when: Expr, b: Expr| {
        Some(raw("Piecewise", vec![list(vec![list(vec![a, when])]), b]))
    };
    let above = |u: &Expr| raw("LessEqual", vec![int(0), u.clone()]);
    e.swap_with(&mut |p| {
        let mut args = vec![];
        if matches!(p.head(), "Abs" | "Max" | "Min" | "Sign" | "UnitStep") {
            args.extend(p.args().iter().map(by_cases));
        }
        let u = args.first()?.clone();
        match p.head() {
            "Abs" => either(u.clone(), above(&u), -u),
            "UnitStep" if args.len() == 1 => either(int(1), above(&u), int(0)),
            "Sign" => {
                let down = either(int(0), raw("Equal", vec![u.clone(), int(0)]), int(-1))?;
                either(int(1), raw("Less", vec![int(0), u]), down)
            }
            head @ ("Max" | "Min") => {
                let mut best = u;
                for a in args.drain(1..) {
                    let gap = if head == "Max" {
                        &best - &a
                    } else {
                        &a - &best
                    };
                    best = either(best, above(&gap), a)?;
                }
                Some(best)
            }
            _ => None,
        }
    })
}
