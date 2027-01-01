use dashu::{
    base::{Abs, Sign},
    integer::{IBig, UBig},
    rational::RBig,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
    ops::{Add, Div, Mul, Neg, Sub},
    rc::Rc,
};

pub type Name = Rc<str>;

// Every letter stands for a real number. A root or log of a negative number has no value.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Expr {
    Num(RBig),
    Str(Name),
    Sym(Name),
    Call(Name, Vec<Expr>),
}
pub use Expr::*;

pub const CONSTANTS: [&str; 5] = ["Pi", "E", "Catalan", "EulerGamma", "GoldenRatio"];
const WORDS: [&str; 12] = [
    "Infinity",
    "Indeterminate",
    "ComplexInfinity",
    "True",
    "False",
    "Reals",
    "Integers",
    "All",
    "Null",
    "$Failed",
    "I",
    "None",
];

pub fn int(n: i64) -> Expr {
    Num(RBig::from(n))
}

pub fn ratio(top: i64, bottom: i64) -> Expr {
    Num(RBig::from_parts_signed(top.into(), bottom.into()))
}

pub fn sym(name: &str) -> Expr {
    Sym(name.into())
}

pub fn raw(head: &str, args: Vec<Expr>) -> Expr {
    Call(head.into(), args)
}

pub fn list(items: Vec<Expr>) -> Expr {
    raw("List", items)
}

pub fn is_claim(e: &Expr) -> bool {
    matches!(
        e.head(),
        "Equal"
            | "Unequal"
            | "Less"
            | "LessEqual"
            | "Greater"
            | "GreaterEqual"
            | "And"
            | "Or"
            | "Not"
            | "Implies"
    )
}

// Something true or false, as far as it shows
pub fn true_or_false(e: &Expr) -> bool {
    is_claim(e)
        || e.is_sym("True")
        || e.is_sym("False")
        || matches!(e.head(), "Element" | "ForAll" | "Exists")
        || e.head().ends_with('Q')
}

pub fn truth(yes: bool) -> Expr {
    sym(if yes { "True" } else { "False" })
}

pub fn sqrt(e: Expr) -> Expr {
    pow(e, ratio(1, 2))
}

pub fn exp(e: Expr) -> Expr {
    pow(sym("E"), e)
}

pub fn is_whole(n: &RBig) -> bool {
    n.is_int()
}

pub fn negative(n: &RBig) -> bool {
    n.sign() == Sign::Negative && !n.is_zero()
}

pub fn small(n: &RBig) -> Option<i64> {
    if n.is_int() {
        i64::try_from(n.numerator().clone()).ok()
    } else {
        None
    }
}

impl Expr {
    pub fn args(&self) -> &[Expr] {
        match self {
            Call(_, args) => args,
            _ => &[],
        }
    }

    pub fn head(&self) -> &str {
        match self {
            Num(n) if n.is_int() => "Integer",
            Num(_) => "Rational",
            Str(_) => "String",
            Sym(_) => "Symbol",
            Call(head, _) => head,
        }
    }

    pub fn is(&self, head: &str) -> bool {
        matches!(self, Call(h, _) if &**h == head)
    }

    pub fn is_sym(&self, name: &str) -> bool {
        matches!(self, Sym(s) if &**s == name)
    }

    pub fn num(&self) -> Option<&RBig> {
        match self {
            Num(n) => Some(n),
            _ => None,
        }
    }

    pub fn whole(&self) -> Option<i64> {
        self.num().and_then(small)
    }

    pub fn is_zero(&self) -> bool {
        self.num().is_some_and(|n| n.is_zero())
    }

    pub fn is_one(&self) -> bool {
        self.num().is_some_and(|n| n.is_one())
    }

    pub fn has(&self, part: &Expr) -> bool {
        self == part || self.args().iter().any(|a| a.has(part))
    }

    pub fn has_head(&self, heads: &[&str]) -> bool {
        matches!(self, Call(h, _) if heads.contains(&&**h))
            || self.args().iter().any(|a| a.has_head(heads))
    }

    pub fn infinite(&self) -> bool {
        self.is_sym("Infinity")
            || self.is("Times") && self.args().iter().any(|a| a.is_sym("Infinity"))
    }

    pub fn undefined(&self) -> bool {
        self.has(&sym("Indeterminate")) || self.has(&sym("ComplexInfinity"))
    }

    // The letters a formula depends on. Pi and E are not letters.
    pub fn letters(&self) -> BTreeSet<Name> {
        let mut out = BTreeSet::new();
        self.gather(&mut out);
        out
    }

    fn gather(&self, out: &mut BTreeSet<Name>) {
        match self {
            Sym(s) if !CONSTANTS.contains(&&**s) && !WORDS.contains(&&**s) => {
                out.insert(s.clone());
            }
            Call(_, args) => args.iter().for_each(|a| a.gather(out)),
            _ => {}
        }
    }

    // Swap parts from the top down. The rest is rebuilt, so the result is tidy again.
    pub fn swap_with(&self, change: &mut dyn FnMut(&Expr) -> Option<Expr>) -> Expr {
        if let Some(new) = change(self) {
            return new;
        }
        match self {
            Call(head, args) => call(
                head,
                args.iter().map(|a| a.swap_with(change)).collect::<Vec<_>>(),
            ),
            _ => self.clone(),
        }
    }

    pub fn swap(&self, from: &Expr, to: &Expr) -> Expr {
        if !self.has(from) {
            return self.clone();
        }
        self.swap_with(&mut |e| (e == from).then(|| to.clone()))
    }

    pub fn swap_all(&self, pairs: &[(Expr, Expr)]) -> Expr {
        self.swap_with(&mut |e| pairs.iter().find(|p| p.0 == *e).map(|p| p.1.clone()))
    }

    pub fn size(&self) -> usize {
        match self {
            Num(n) => 1 + n.numerator().to_string().len() / 4 + usize::from(!n.is_int()),
            Call(_, args) => 1 + args.iter().map(|a| a.size()).sum::<usize>(),
            _ => 1,
        }
    }

    pub fn terms(&self) -> Vec<Expr> {
        if self.is("Plus") {
            self.args().to_vec()
        } else {
            vec![self.clone()]
        }
    }

    pub fn factors(&self) -> Vec<Expr> {
        if self.is("Times") {
            self.args().to_vec()
        } else {
            vec![self.clone()]
        }
    }

    // x^3 is (x, 3) and x is (x, 1)
    pub fn base_power(&self) -> (Expr, Expr) {
        if self.is("Power") {
            (self.args()[0].clone(), self.args()[1].clone())
        } else {
            (self.clone(), int(1))
        }
    }

    // Below 0 an odd inner power keeps the sign. A fractional one rules out that base.
    // A letter may be even, so Sqrt[x^a] need not be x^(a/2).
    pub fn can_join_power(&self, outer: &Expr) -> bool {
        self.is("Power")
            && (outer.num().is_some_and(is_whole)
                || nonneg(&self.args()[0])
                || self.args()[1].num().is_some_and(|n| !n.is_int())
                || self.args()[1].whole().is_some_and(|n| n % 2 != 0))
    }

    // Sqrt[x^3] is x^(3/2) wherever it has a value. Only for questions about those places
    pub fn join_powers(&self) -> Expr {
        self.swap_with(&mut |p| {
            let (outer, k) = p.base_power();
            if !p.is("Power") || !outer.is("Power") {
                return None;
            }
            let base = outer.join_powers();
            let k = k.join_powers();
            if !base.can_join_power(&k) {
                return Some(pow(base, k));
            }
            let (inner, j) = base.base_power();
            Some(pow(inner, j * k))
        })
    }

    // 3 x y is (3, x y)
    pub fn split_number(&self) -> (RBig, Expr) {
        match self {
            Num(n) => (n.clone(), int(1)),
            Call(h, args) if &**h == "Times" => match &args[0] {
                Num(n) if args.len() == 2 => (n.clone(), args[1].clone()),
                Num(n) => (n.clone(), raw("Times", args[1..].to_vec())),
                _ => (RBig::ONE, self.clone()),
            },
            _ => (RBig::ONE, self.clone()),
        }
    }

    // Parts of a product without and with x
    pub fn split_letter(&self, x: &Expr) -> (Expr, Expr) {
        let (mut free, mut bound) = (vec![], vec![]);
        for f in self.factors() {
            if f.has(x) { &mut bound } else { &mut free }.push(f);
        }
        (mul(free), mul(bound))
    }

    pub fn leading_minus(&self) -> bool {
        match self {
            Num(n) => negative(n),
            Call(h, _) if &**h == "Times" => negative(&self.split_number().0),
            Call(h, args) if &**h == "Plus" => args.iter().all(|a| a.leading_minus()),
            _ => false,
        }
    }
}

macro_rules! operator {
    ($name:ident, $method:ident, $how:expr) => {
        impl $name<Expr> for Expr {
            type Output = Expr;
            fn $method(self, other: Expr) -> Expr {
                $how(self, other)
            }
        }
        impl $name<&Expr> for Expr {
            type Output = Expr;
            fn $method(self, other: &Expr) -> Expr {
                $how(self, other.clone())
            }
        }
        impl $name<Expr> for &Expr {
            type Output = Expr;
            fn $method(self, other: Expr) -> Expr {
                $how(self.clone(), other)
            }
        }
        impl $name<&Expr> for &Expr {
            type Output = Expr;
            fn $method(self, other: &Expr) -> Expr {
                $how(self.clone(), other.clone())
            }
        }
    };
}
operator!(Add, add, |a, b| self::add(vec![a, b]));
operator!(Sub, sub, |a, b: Expr| self::add(vec![a, -b]));
operator!(Mul, mul, |a, b| self::mul(vec![a, b]));
operator!(Div, div, |a, b| self::mul(vec![a, pow(b, int(-1))]));

impl Neg for Expr {
    type Output = Expr;
    fn neg(self) -> Expr {
        mul(vec![int(-1), self])
    }
}

impl Neg for &Expr {
    type Output = Expr;
    fn neg(self) -> Expr {
        -self.clone()
    }
}

pub fn add(items: Vec<Expr>) -> Expr {
    let mut total = RBig::ZERO;
    let mut parts: BTreeMap<Expr, RBig> = BTreeMap::new();
    let (mut up, mut down, mut poles) = (false, false, 0);
    let mut todo = items;
    while let Some(item) = todo.pop() {
        match item {
            Num(n) => total += n,
            Call(h, inner) if &*h == "Plus" => todo.extend(inner),
            Sym(ref s) if &**s == "Indeterminate" => return item,
            Sym(ref s) if &**s == "ComplexInfinity" => poles += 1,
            other => {
                let (n, rest) = other.split_number();
                if rest.is_sym("Infinity") {
                    if negative(&n) {
                        down = true;
                    } else {
                        up = true;
                    }
                }
                *parts.entry(rest).or_default() += n;
            }
        }
    }
    if up && down || poles > 1 || poles == 1 && (up || down) {
        return sym("Indeterminate");
    }
    if poles == 1 {
        return sym("ComplexInfinity");
    }
    if up || down {
        return if up {
            sym("Infinity")
        } else {
            raw("Times", vec![int(-1), sym("Infinity")])
        };
    }
    let mut out = vec![];
    if !total.is_zero() {
        out.push(Num(total));
    }
    for (rest, n) in parts {
        if n.is_zero() {
            continue;
        }
        out.push(if n.is_one() {
            rest
        } else {
            let mut args = vec![Num(n)];
            args.extend(rest.factors());
            raw("Times", args)
        });
    }
    match out.len() {
        0 => int(0),
        1 => out.pop().unwrap(),
        _ => raw("Plus", out),
    }
}

pub fn mul(items: Vec<Expr>) -> Expr {
    let mut n = RBig::ONE;
    let mut powers: BTreeMap<Expr, Vec<Expr>> = BTreeMap::new();
    let mut pole = false;
    let mut todo = items;
    while let Some(item) = todo.pop() {
        match item {
            Num(x) => n *= x,
            Call(h, inner) if &*h == "Times" => todo.extend(inner),
            Sym(ref s) if &**s == "Indeterminate" => return item,
            Sym(ref s) if &**s == "ComplexInfinity" => pole = true,
            other => {
                let (base, power) = other.base_power();
                powers.entry(base).or_default().push(power);
            }
        }
    }
    if n.is_zero() {
        return if pole || powers.contains_key(&sym("Infinity")) {
            sym("Indeterminate")
        } else {
            int(0)
        };
    }
    if pole {
        return sym("ComplexInfinity");
    }
    let (mut out, mut again) = (vec![], false);
    for (base, mut exps) in powers {
        let part = if exps.len() == 1 {
            let e = exps.pop().unwrap();
            if e.is_one() {
                base.clone()
            } else {
                raw("Power", vec![base.clone(), e])
            }
        } else {
            let part = pow(base.clone(), add(exps));
            again |= part.base_power().0 != base;
            part
        };
        out.push(part);
    }
    if again {
        out.push(Num(n));
        return mul(out);
    }
    if out.iter().any(|e| e.is_sym("Infinity")) {
        // A positive letter times infinity stays infinite. The sign of anything else is not known here
        for part in &out {
            if !part.is_sym("Infinity") && !positive(part) {
                return sym("Indeterminate");
            }
        }
        return if negative(&n) {
            raw("Times", vec![int(-1), sym("Infinity")])
        } else {
            sym("Infinity")
        };
    }
    if out.is_empty() {
        return Num(n);
    }
    if !n.is_one() {
        // 2 (x + y) stays a sum so like terms still meet
        if out.len() == 1 && out[0].is("Plus") {
            return add(out[0]
                .args()
                .iter()
                .map(|t| mul(vec![Num(n.clone()), t.clone()]))
                .collect());
        }
        out.insert(0, Num(n));
    }
    if out.len() == 1 {
        return out.pop().unwrap();
    }
    raw("Times", out)
}

// Small prime factors. What is left over stays in one piece.
// The p in b^p == a, when it is a fraction
fn power_between(a: &RBig, b: &RBig) -> Option<RBig> {
    let count = |n: &RBig| -> Option<Vec<(UBig, i64)>> {
        if n.is_zero() || negative(n) {
            return None;
        }
        let mut out = vec![];
        for (p, k) in primes(&UBig::try_from(n.numerator().clone()).ok()?) {
            out.push((p, k as i64));
        }
        for (p, k) in primes(n.denominator()) {
            out.push((p, -(k as i64)));
        }
        out.sort();
        Some(out)
    };
    let (p, q) = (count(a)?, count(b)?);
    let share = |x: i64, y: i64| RBig::from(x) / RBig::from(y);
    let first = share(p.first()?.1, q.first()?.1);
    let same = p.len() == q.len()
        && p.iter()
            .zip(&q)
            .all(|(x, y)| x.0 == y.0 && share(x.1, y.1) == first);
    same.then_some(first)
}

pub fn primes(n: &UBig) -> Vec<(UBig, usize)> {
    let mut out = vec![];
    let mut rest = n.clone();
    let mut p = 2u32;
    while p < 5000 && rest > UBig::ONE {
        let mut count = 0;
        while (&rest % p) == 0 {
            rest /= p;
            count += 1;
        }
        if count > 0 {
            out.push((UBig::from(p), count));
        }
        if UBig::from(p) * p > rest {
            break;
        }
        p += if p == 2 { 1 } else { 2 };
    }
    if rest > UBig::ONE {
        // 5003^2 should still give a clean square root
        for k in (2..6).rev() {
            let (root, exact) = rest.nth_root_with_exact(k);
            if exact {
                out.push((root, k));
                return out;
            }
        }
        out.push((rest, 1));
    }
    out
}

fn number_root(n: &RBig, e: &RBig) -> Expr {
    let mut outside = RBig::ONE;
    let mut parts = vec![];
    for (side, flip) in [
        (n.numerator().clone().abs().try_into().unwrap(), 1i64),
        (n.denominator().clone(), -1),
    ] {
        for (p, k) in primes(&side) {
            let full = e * RBig::from(k as i64 * flip);
            let whole = full.floor();
            let left = &full - RBig::from(whole.clone());
            outside *= RBig::from(p.clone()).pow(isize::try_from(whole).unwrap());
            if !left.is_zero() {
                parts.push(raw("Power", vec![Num(p.into()), Num(left)]));
            }
        }
    }
    parts.push(Num(outside));
    mul(parts)
}

pub fn pow(base: Expr, e: Expr) -> Expr {
    if e.is_zero() && base.is_zero() {
        return sym("Indeterminate");
    }
    if e.is_zero() || base.is_one() {
        return int(1);
    }
    if e.is_one() {
        return base;
    }
    if base.undefined() || e.undefined() {
        return sym("Indeterminate");
    }
    if e.infinite() {
        let down = e.leading_minus();
        let grows = match &base {
            Num(b) if negative(b) => return sym("Indeterminate"),
            Num(b) => *b > RBig::ONE,
            Sym(s) if &**s == "E" || &**s == "Pi" => true,
            _ => return raw("Power", vec![base, e]),
        };
        return if grows == down {
            int(0)
        } else {
            sym("Infinity")
        };
    }
    if base.infinite() {
        let Num(n) = &e else {
            return raw("Power", vec![base, e]);
        };
        if negative(n) {
            return int(0);
        }
        return match (base.leading_minus(), small(n)) {
            (false, _) => sym("Infinity"),
            (true, Some(k)) if k % 2 == 0 => sym("Infinity"),
            (true, Some(_)) => base,
            _ => sym("Indeterminate"),
        };
    }
    if let (Num(b), Num(n)) = (&base, &e) {
        if b.is_zero() {
            return if negative(n) {
                sym("ComplexInfinity")
            } else {
                int(0)
            };
        }
        // Anything larger has too many digits to write out
        if n.clone().abs() < RBig::from(100_000) {
            match small(n) {
                Some(k) => return Num(b.pow(k as isize)),
                None if !negative(b) => return number_root(b, n),
                None => {}
            }
        }
        return raw("Power", vec![base, e]);
    }
    if let Num(b) = &base {
        // 4^n becomes 2^(2 n), so powers of the same prime meet
        if !negative(b) && !b.is_zero() {
            let mut parts = vec![];
            for (side, flip) in [
                (UBig::try_from(b.numerator().clone()).unwrap(), 1i64),
                (b.denominator().clone(), -1),
            ] {
                for (p, k) in primes(&side) {
                    parts.push((p, int(k as i64 * flip) * &e));
                }
            }
            if parts.len() == 1 && parts[0].1 == e {
                return raw("Power", vec![base, e]);
            }
            return mul(parts
                .into_iter()
                .map(|(p, k)| raw("Power", vec![Num(p.into()), k]))
                .collect());
        }
        return raw("Power", vec![base, e]);
    }
    if base.is_sym("E") {
        // E^(a + 2 Log[x]) is x^2 E^a
        let (mut keep, mut outside) = (vec![], vec![]);
        for term in e.terms() {
            let fs = term.factors();
            if let Some(i) = fs.iter().position(|f| f.is("Log")) {
                let mut rest = fs.clone();
                let log = rest.remove(i);
                outside.push(pow(log.args()[0].clone(), mul(rest)));
            } else {
                keep.push(term);
            }
        }
        if !outside.is_empty() {
            outside.push(pow(base, add(keep)));
            return mul(outside);
        }
        return raw("Power", vec![base, e]);
    }
    let whole = e.whole().is_some();
    match &base {
        Call(h, args) if &**h == "Power" => {
            let (inner, k) = (args[0].clone(), args[1].clone());
            let small = matches!(&k, Num(n) if !negative(n) && *n < RBig::ONE);
            if whole || small || nonneg(&inner) {
                return pow(inner, k * e);
            }
            if k.whole().is_some_and(|k| k % 2 == 0) {
                return pow(call("Abs", vec![inner]), k * e);
            }
            // Sqrt[x^3] is x^(3/2) only while x is not below 0
        }
        Call(h, args) if &**h == "Times" => {
            if whole {
                return mul(args.iter().map(|a| pow(a.clone(), e.clone())).collect());
            }
            let (mut out, mut keep) = (vec![], vec![]);
            for a in args {
                match a {
                    Num(n) if negative(n) => {
                        out.push(pow(Num(-n.clone()), e.clone()));
                        keep.push(int(-1));
                    }
                    a if nonneg(a) => out.push(pow(a.clone(), e.clone())),
                    a => keep.push(a.clone()),
                }
            }
            if out.is_empty() || keep.len() == args.len() {
                return raw("Power", vec![base, e]);
            }
            if !keep.is_empty() {
                let inside = mul(keep);
                out.push(if inside.is("Times") {
                    raw("Power", vec![inside, e])
                } else {
                    pow(inside, e)
                });
            }
            return mul(out);
        }
        Call(h, args) if &**h == "Plus" => {
            // Sqrt[4 x + 4 y] is 2 Sqrt[x + y]
            let mut common: Option<RBig> = None;
            for a in args {
                let n = a.split_number().0.abs();
                common = Some(match common {
                    None => n,
                    Some(c) => gcd(&c, &n),
                });
            }
            let mut common = common.unwrap();
            if whole && args.iter().all(|a| a.leading_minus()) {
                common = -common;
            }
            if !common.is_one() {
                let inside = mul(vec![Num(RBig::ONE / &common), base.clone()]);
                return pow(Num(common), e.clone()) * raw("Power", vec![inside, e]);
            }
        }
        _ => {}
    }
    raw("Power", vec![base, e])
}

pub fn gcd(a: &RBig, b: &RBig) -> RBig {
    if a.is_zero() {
        return b.clone();
    }
    if b.is_zero() {
        return a.clone();
    }
    use dashu::base::Gcd;
    let top = a.numerator().clone().gcd(b.numerator().clone());
    let bottom = a.denominator() * b.denominator() / a.denominator().gcd(b.denominator());
    RBig::from_parts(top.into(), bottom)
}

// True only when it holds for every real value of the letters
pub fn positive(e: &Expr) -> bool {
    match e {
        Num(n) => !negative(n) && !n.is_zero(),
        Sym(s) => CONSTANTS.contains(&&**s) || &**s == "Infinity",
        Call(h, args) => match &**h {
            "Power" => positive(&args[0]),
            "Times" => args.iter().all(positive),
            "Plus" => args.iter().all(nonneg) && args.iter().any(positive),
            "Cosh" => true,
            _ => false,
        },
        _ => false,
    }
}

pub fn nonneg(e: &Expr) -> bool {
    if positive(e) || e.is_zero() {
        return true;
    }
    match e {
        Call(h, args) => match &**h {
            "Power" => match &args[1] {
                Num(n) if n.is_int() => small(n).is_some_and(|k| k % 2 == 0) || nonneg(&args[0]),
                // (-2)^k is below 0 where k is odd
                Num(_) => true,
                _ => nonneg(&args[0]),
            },
            "Times" | "Plus" | "Min" => args.iter().all(nonneg),
            "Max" => args.iter().any(nonneg),
            "Abs" => true,
            _ => false,
        },
        _ => false,
    }
}

// Sin and Cos of a twelfth of a turn or so. Anything else stays as it is.
fn trig_value(head: &str, turns: &RBig) -> Option<Expr> {
    let twelfths = turns * RBig::from(12);
    let k = small(&twelfths)?.rem_euclid(24);
    let k = if head == "Cos" { (k + 6) % 24 } else { k };
    let (k, sign) = if k >= 12 { (k - 12, -1) } else { (k, 1) };
    let k = if k > 6 { 12 - k } else { k };
    let r = |n: i64| sqrt(int(n));
    let v = match k {
        0 => int(0),
        1 => (r(6) - r(2)) / int(4),
        2 => ratio(1, 2),
        3 => r(2) / int(2),
        4 => r(3) / int(2),
        5 => (r(6) + r(2)) / int(4),
        _ => int(1),
    };
    Some(int(sign) * v)
}

fn turns_of(e: &Expr) -> Option<RBig> {
    let (n, rest) = e.split_number();
    if e.is_zero() {
        return Some(RBig::ZERO);
    }
    rest.is_sym("Pi").then_some(n)
}

const ODD: [&str; 9] = [
    "Sin", "Tan", "ArcSin", "ArcTan", "Sinh", "Tanh", "ArcSinh", "ArcTanh", "Erf",
];

// Cos[ArcTan[x, y]] is x over the length of (x, y), and so on. The angle itself was never needed
fn undone(head: &str, angle: &Expr) -> Option<Expr> {
    let Call(inner, args) = angle else {
        return None;
    };
    let u = args.first()?;
    let square = |e: &Expr| pow(e.clone(), int(2));
    if let ("ArcTan", [a, b]) = (&**inner, &args[..]) {
        let long = sqrt(square(a) + square(b));
        return match head {
            "Sin" => Some(b / long),
            "Cos" => Some(a / long),
            "Tan" => Some(b / a),
            _ => None,
        };
    }
    let (down, up) = (sqrt(int(1) - square(u)), sqrt(int(1) + square(u)));
    Some(match (head, &**inner) {
        ("Sin", "ArcSin") | ("Cos", "ArcCos") | ("Tan", "ArcTan") => u.clone(),
        ("Sinh", "ArcSinh") | ("Cosh", "ArcCosh") | ("Tanh", "ArcTanh") => u.clone(),
        ("Sin", "ArcCos") | ("Cos", "ArcSin") => down,
        ("Tan", "ArcSin") => u / down,
        ("Tan", "ArcCos") => down / u,
        ("Sin", "ArcTan") => u / up,
        ("Cos", "ArcTan") => int(1) / up,
        ("Cosh", "ArcSinh") => up,
        _ => return None,
    })
}

// Build a call and apply the rules that always hold
pub fn call(head: &str, args: Vec<Expr>) -> Expr {
    match head {
        "Plus" => return add(args),
        "Times" => return mul(args),
        "Power" if args.len() == 2 => {
            let mut it = args.into_iter();
            return pow(it.next().unwrap(), it.next().unwrap());
        }
        "Max" | "Min" => return extreme(head, args),
        "Binomial" if args.len() == 2 => {
            if let (Some(n), Some(k)) = (args[0].whole(), args[1].whole())
                && (0..100_000).contains(&n)
            {
                if k < 0 || k > n {
                    return int(0);
                }
                let mut out = RBig::ONE;
                for i in 0..k.min(n - k) {
                    out = out * RBig::from(n - i) / RBig::from(i + 1);
                }
                return Num(out);
            }
            // A few factors, written out
            if let Some(k) = args[1].whole().filter(|k| (0..=6).contains(k)) {
                let mut parts: Vec<Expr> = (0..k).map(|i| &args[0] - int(i)).collect();
                parts.push(int(1) / call("Factorial", vec![int(k)]));
                return mul(parts);
            }
        }
        "Mod" if args.len() == 2 => {
            if let (Num(a), Num(b)) = (&args[0], &args[1])
                && !b.is_zero()
            {
                return Num(a - b * RBig::from((a / b).floor()));
            }
        }
        "Log" if args.len() == 2 => {
            if let (Num(a), Num(b)) = (&args[1], &args[0])
                && let Some(p) = power_between(a, b)
            {
                return Num(p);
            }
            return call("Log", vec![args[1].clone()]) / call("Log", vec![args[0].clone()]);
        }
        "ArcTan" if args.len() == 2 => {
            let (x, y) = (&args[0], &args[1]);
            if positive(x) {
                return call("ArcTan", vec![y / x]);
            }
            let (up, down) = (positive(y), positive(&-y));
            if x.is_zero() && (up || down || y.is_zero()) {
                return match (up, down) {
                    (true, _) => sym("Pi") / int(2),
                    (_, true) => sym("Pi") / int(-2),
                    _ => sym("Indeterminate"),
                };
            }
            if positive(&-x) && (up || down || y.is_zero()) {
                let turn = if down { -sym("Pi") } else { sym("Pi") };
                return call("ArcTan", vec![y / x]) + turn;
            }
        }
        _ => {}
    }
    if args.len() != 1 || head == "List" {
        return raw(head, args);
    }
    let x = &args[0];
    if x.undefined() {
        return sym("Indeterminate");
    }
    if ODD.contains(&head) && x.leading_minus() {
        return -call(head, vec![-x]);
    }
    if matches!(head, "Sin" | "Cos" | "Tan" | "Sinh" | "Cosh" | "Tanh")
        && let Some(v) = undone(head, x)
    {
        return v;
    }
    match head {
        "Exp" => return exp(x.clone()),
        "Sqrt" => return sqrt(x.clone()),
        // The real one, so it is -2 for -8
        "CubeRoot" => return pow(call("Abs", args.clone()), ratio(1, 3)) * call("Sign", args),
        "Log2" => return call("Log", vec![int(2), x.clone()]),
        "Log10" => return call("Log", vec![int(10), x.clone()]),
        "Sin" | "Cos" => {
            if head == "Cos" && x.leading_minus() {
                return call("Cos", vec![-x]);
            }
            if let Some(v) = turns_of(x).and_then(|t| trig_value(head, &t)) {
                return v;
            }
        }
        "Tan" => {
            if let Some(t) = turns_of(x)
                && let (Some(s), Some(c)) = (trig_value("Sin", &t), trig_value("Cos", &t))
            {
                if c.is_zero() {
                    return sym("ComplexInfinity");
                }
                if s.is_zero() {
                    return int(0);
                }
                let third = small(&(&t * RBig::from(12))).map(|k| k.rem_euclid(12));
                return match third {
                    Some(1) => int(2) - sqrt(int(3)),
                    Some(2) => sqrt(int(3)) / int(3),
                    Some(3) => int(1),
                    Some(4) => sqrt(int(3)),
                    Some(5) => int(2) + sqrt(int(3)),
                    Some(7) => int(-2) - sqrt(int(3)),
                    Some(8) => -sqrt(int(3)),
                    Some(9) => int(-1),
                    Some(10) => -sqrt(int(3)) / int(3),
                    _ => sqrt(int(3)) - int(2),
                };
            }
        }
        "Cot" => return call("Cos", args.clone()) / call("Sin", args),
        "Sec" => return int(1) / call("Cos", args),
        "Csc" => return int(1) / call("Sin", args),
        "Coth" => return call("Cosh", args.clone()) / call("Sinh", args),
        "ArcSec" => return call("ArcCos", vec![int(1) / &args[0]]),
        "ArcCsc" => return call("ArcSin", vec![int(1) / &args[0]]),
        // Wolfram's ArcCot jumps at 0, where it is Pi/2
        "ArcCot" if args[0].is_zero() => return sym("Pi") / int(2),
        "ArcCot" if x.num().is_some() => return call("ArcTan", vec![int(1) / x]),
        "ArcCot" => {
            let half = sym("Pi") / int(2);
            let below = raw("Less", vec![x.clone(), int(0)]);
            let negative = list(vec![-&half, below]);
            let offset = raw("Piecewise", vec![list(vec![negative]), half]);
            return offset - call("ArcTan", args);
        }
        "ArcSech" => return call("ArcCosh", vec![int(1) / &args[0]]),
        "ArcCsch" => return call("ArcSinh", vec![int(1) / &args[0]]),
        "ArcCoth" => return call("ArcTanh", vec![int(1) / &args[0]]),
        "Sech" => return int(1) / call("Cosh", args),
        "Csch" => return int(1) / call("Sinh", args),
        "Log" => {
            if x.is_one() {
                return int(0);
            }
            if x.is_zero() {
                return raw("Times", vec![int(-1), sym("Infinity")]);
            }
            if x.is_sym("Infinity") {
                return x.clone();
            }
            if x.is_sym("E") {
                return int(1);
            }
            if let Num(n) = x
                && !negative(n)
            {
                let mut out = vec![];
                for (side, flip) in [
                    (UBig::try_from(n.numerator().clone()).unwrap(), 1i64),
                    (n.denominator().clone(), -1),
                ] {
                    for (p, k) in primes(&side) {
                        out.push(int(k as i64 * flip) * raw("Log", vec![Num(p.into())]));
                    }
                }
                return add(out);
            }
            let (b, e) = x.base_power();
            if x.is("Power") && positive(&b) {
                return e * call("Log", vec![b]);
            }
            if x.is("Times") && args[0].args().iter().any(positive) {
                let (mut out, mut keep) = (vec![], vec![]);
                for f in x.args() {
                    if positive(f) {
                        out.push(call("Log", vec![f.clone()]));
                    } else {
                        keep.push(f.clone());
                    }
                }
                if !keep.is_empty() {
                    out.push(raw("Log", vec![mul(keep)]));
                }
                return add(out);
            }
        }
        "ArcTan" => {
            if x.is_sym("Infinity") {
                return sym("Pi") / int(2);
            }
            for (v, part) in [
                (int(0), 0),
                (int(2) - sqrt(int(3)), 1),
                (sqrt(int(3)) / int(3), 2),
                (int(1), 3),
                (sqrt(int(3)), 4),
                (int(2) + sqrt(int(3)), 5),
            ] {
                if *x == v {
                    return ratio(part, 12) * sym("Pi");
                }
            }
        }
        "ArcSin" | "ArcCos" => {
            let plain = if x.leading_minus() { -x } else { x.clone() };
            for k in 0..=6 {
                if trig_value("Sin", &(RBig::from(k) / RBig::from(12))) == Some(plain.clone()) {
                    let angle = ratio(k as i64, 12) * sym("Pi");
                    if head == "ArcSin" {
                        return angle;
                    }
                    let half = sym("Pi") / int(2);
                    return if x.leading_minus() {
                        half + angle
                    } else {
                        half - angle
                    };
                }
            }
        }
        "Sinh" | "Tanh" | "ArcSinh" | "ArcTanh" | "Erf" if x.is_zero() => return int(0),
        "ArcCosh" if x.is_one() => return int(0),
        "Tanh" | "Erf" if x.is_sym("Infinity") => return int(1),
        "Sinh" | "Cosh" | "ArcSinh" if x.is_sym("Infinity") => return x.clone(),
        "Cosh" => {
            if x.is_zero() {
                return int(1);
            }
            if x.leading_minus() {
                return call("Cosh", vec![-x]);
            }
        }
        "Erfc" => return int(1) - call("Erf", args),
        "Abs" => {
            if nonneg(x) {
                return x.clone();
            }
            if x.leading_minus() {
                return call("Abs", vec![-x]);
            }
            if x.infinite() {
                return sym("Infinity");
            }
            if x.is("Times") {
                let (mut out, mut keep) = (vec![], vec![]);
                for f in x.args() {
                    if nonneg(f) {
                        out.push(f.clone());
                    } else {
                        keep.push(f.clone());
                    }
                }
                if !out.is_empty() {
                    out.push(call("Abs", vec![mul(keep)]));
                    return mul(out);
                }
            }
            if x.is("Power") && x.args()[1].whole().is_some() {
                return pow(call("Abs", vec![x.args()[0].clone()]), x.args()[1].clone());
            }
        }
        "Sign" => {
            if x.is_zero() {
                return int(0);
            }
            if positive(x) {
                return int(1);
            }
            if x.leading_minus() {
                return -call("Sign", vec![-x]);
            }
        }
        "Floor" | "Ceiling" | "Round" => {
            if let Num(n) = x {
                return Num(RBig::from(match head {
                    "Floor" => n.floor(),
                    "Ceiling" => n.ceil(),
                    // Halves go to the even side, as in Wolfram
                    _ => {
                        let low = n.floor();
                        let left = n - RBig::from(low.clone());
                        let half = RBig::from_parts(1.into(), 2u8.into());
                        let odd = &low % 2 != 0;
                        if left > half || left == half && odd {
                            low + 1
                        } else {
                            low
                        }
                    }
                }));
            }
        }
        "Factorial" | "Gamma" => {
            let shift = i64::from(head == "Gamma");
            if let Some(n) = x.whole().map(|n| n - shift) {
                if n < 0 {
                    return sym("ComplexInfinity");
                }
                if n < 3000 {
                    let mut out = IBig::ONE;
                    for i in 2..=n {
                        out *= i;
                    }
                    return Num(out.into());
                }
            }
            // Gamma[5/2] is 3/4 Sqrt[Pi]
            if let Num(n) = x {
                let mut n = n + RBig::from(1 - shift);
                if *n.denominator() == UBig::from(2u8)
                    && n < RBig::from(500)
                    && n > RBig::from(-500)
                {
                    let mut out = RBig::ONE;
                    let half = RBig::from_parts(1.into(), 2u8.into());
                    while n > half {
                        n -= RBig::ONE;
                        out *= &n;
                    }
                    while n < half {
                        out /= &n;
                        n += RBig::ONE;
                    }
                    return Num(out) * sqrt(sym("Pi"));
                }
            }
        }
        "Zeta" => {
            // For even s this is a share of Pi^s. Each share is 2/(s + 1) of the products of two smaller ones
            if let Some(s) = x.whole().filter(|s| *s > 0 && *s <= 40 && s % 2 == 0) {
                let mut share = vec![RBig::ZERO, RBig::from_parts(1.into(), 6u8.into())];
                for n in 2..=(s / 2) as usize {
                    let mut sum = RBig::ZERO;
                    for j in 1..n {
                        sum += &share[j] * &share[n - j];
                    }
                    share.push(sum * RBig::from_parts(2.into(), (2 * n + 1).into()));
                }
                return Num(share.pop().unwrap()) * pow(sym("Pi"), int(s));
            }
        }
        "Not" => return negate(x),
        _ => {}
    }
    raw(head, args)
}

fn extreme(head: &str, args: Vec<Expr>) -> Expr {
    let (mut items, mut todo) = (vec![], args);
    while let Some(a) = todo.pop() {
        if a.is(head) || a.is("List") {
            todo.extend(a.args().to_vec());
        } else {
            items.push(a);
        }
    }
    let mut best: Option<RBig> = None;
    let mut rest = BTreeSet::new();
    for a in items {
        match a {
            Num(n) => {
                best = Some(match best {
                    None => n,
                    Some(b) => {
                        if (n > b) == (head == "Max") {
                            n
                        } else {
                            b
                        }
                    }
                });
            }
            other => {
                rest.insert(other);
            }
        }
    }
    let mut out: Vec<Expr> = rest.into_iter().collect();
    if let Some(b) = best {
        out.insert(0, Num(b));
    }
    if out.len() == 1 {
        return out.pop().unwrap();
    }
    raw(head, out)
}

pub fn negate(e: &Expr) -> Expr {
    match e {
        Sym(s) if &**s == "True" => truth(false),
        Sym(s) if &**s == "False" => truth(true),
        Call(h, args) => match &**h {
            "Not" => args[0].clone(),
            "And" => raw("Or", args.iter().map(negate).collect()),
            "Or" => raw("And", args.iter().map(negate).collect()),
            "Less" => raw("LessEqual", vec![args[1].clone(), args[0].clone()]),
            "LessEqual" => raw("Less", vec![args[1].clone(), args[0].clone()]),
            "Equal" => raw("Unequal", args.clone()),
            "Unequal" => raw("Equal", args.clone()),
            "Implies" => raw("And", vec![args[0].clone(), negate(&args[1])]),
            _ => raw("Not", vec![e.clone()]),
        },
        _ => raw("Not", vec![e.clone()]),
    }
}

// Multiply everything out. Powers of sums below zero stay closed.
pub fn expand(e: &Expr) -> Expr {
    let Call(head, args) = e else {
        return e.clone();
    };
    let args: Vec<Expr> = args.iter().map(expand).collect();
    match &**head {
        "Times" => {
            let mut out = vec![int(1)];
            for a in &args {
                let mut next = vec![];
                for left in &out {
                    for right in a.terms() {
                        next.push(left * &right);
                    }
                }
                out = add(next).terms();
            }
            let sum = add(out);
            // Powers can meet and open again, as in Sqrt[x + y]^2
            if sum.terms().iter().any(|t| {
                t.factors()
                    .iter()
                    .filter(|f| f.is("Plus") || f.is("Power") && opens(f))
                    .count()
                    > 0
                    && t.factors().len() > 1
            }) {
                return expand(&sum);
            }
            sum
        }
        "Power" if args[0].is("Plus") => {
            let Some(k) = args[1].whole().filter(|k| (2..40).contains(k)) else {
                return call(head, args);
            };
            let mut out = int(1);
            for _ in 0..k {
                let mut next = vec![];
                for left in out.terms() {
                    for right in args[0].args() {
                        next.push(&left * right);
                    }
                }
                out = add(next);
            }
            out
        }
        _ => call(head, args),
    }
}

fn opens(f: &Expr) -> bool {
    f.args()[0].is("Plus") && f.args()[1].whole().is_some_and(|k| (2..40).contains(&k))
}

const PLUS: u8 = 31;
const TIMES: u8 = 40;
const DOT: u8 = 49;
const POWER: u8 = 59;
const TOP: u8 = 90;

impl fmt::Display for Expr {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let (text, _) = show(self);
        f.write_str(&text)
    }
}

fn wrap(e: &Expr, need: u8) -> String {
    let (text, own) = show(e);
    if own < need {
        format!("({text})")
    } else {
        text
    }
}

fn join(args: &[Expr], between: &str, need: u8) -> String {
    let parts: Vec<String> = args.iter().map(|a| wrap(a, need)).collect();
    parts.join(between)
}

fn show(e: &Expr) -> (String, u8) {
    let (head, args) = match e {
        Num(n) => {
            let level = if negative(n) {
                PLUS
            } else if n.is_int() {
                TOP
            } else {
                TIMES
            };
            return (n.to_string(), level);
        }
        Str(s) => return (format!("\"{s}\""), TOP),
        // 2d6#7 is the roll 2d6
        Sym(s) => return (s.split('#').next().unwrap().to_string(), TOP),
        Call(head, args) => (&**head, args),
    };
    match head {
        "Plus" => {
            let mut out = String::new();
            for (i, t) in args.iter().enumerate() {
                let minus = t.leading_minus() && !t.is("Plus");
                let part = if minus {
                    wrap(&-t, TIMES)
                } else {
                    wrap(t, PLUS + 1)
                };
                out += match (i, minus) {
                    (0, true) => "-",
                    (0, false) => "",
                    (_, true) => " - ",
                    (_, false) => " + ",
                };
                out += &part;
            }
            (out, PLUS)
        }
        "Times" => show_product(e),
        "Power" => {
            if args[1] == ratio(1, 2) {
                return (format!("Sqrt[{}]", args[0]), TOP);
            }
            if args[1].num().is_some_and(negative) {
                return show_product(e);
            }
            (
                format!("{}^{}", wrap(&args[0], POWER + 1), wrap(&args[1], POWER)),
                POWER,
            )
        }
        "List" => (format!("{{{}}}", join(args, ", ", 0)), TOP),
        "And" => (show_and(args), 22),
        "Or" => (join(args, " || ", 22), 21),
        "Not" => (format!("!{}", wrap(&args[0], TOP)), 23),
        "Less" => (join(args, " < ", PLUS), 29),
        "LessEqual" => (join(args, " <= ", PLUS), 29),
        "Equal" => (join(args, " == ", PLUS), 29),
        "Unequal" => (join(args, " != ", PLUS), 29),
        "Rule" => (join(args, " -> ", 13), 12),
        "Dot" => (join(args, ".", DOT + 1), DOT),
        "Factorial" => (format!("{}!", wrap(&args[0], POWER + 2)), POWER + 1),
        "Function" => (format!("{} &", wrap(&args[0], 10)), 9),
        "Slot" => (format!("#{}", args[0]), TOP),
        "Derivative" if args.len() == 3 => {
            let count = args[0].whole().unwrap_or(1) as usize;
            (
                format!("{}{}[{}]", args[1], "'".repeat(count), args[2]),
                TOP,
            )
        }
        _ => (format!("{head}[{}]", join(args, ", ", 0)), TOP),
    }
}

// 0 < x && x < 1 reads better as 0 < x < 1
fn show_and(args: &[Expr]) -> String {
    let mut out = String::new();
    let mut last: Option<&Expr> = None;
    for a in args {
        let chained = (a.is("Less") || a.is("LessEqual")) && a.args().len() == 2;
        if chained && last == Some(&a.args()[0]) {
            let mark = if a.is("Less") { " < " } else { " <= " };
            out += mark;
            out += &wrap(&a.args()[1], PLUS);
        } else {
            if !out.is_empty() {
                out += " && ";
            }
            out += &wrap(a, 23);
        }
        last = chained.then(|| &a.args()[1]);
    }
    out
}

// 2^x 5^x reads better as 10^x, and Sqrt[2] Sqrt[3] as Sqrt[6]
pub fn join_bases(factors: Vec<Expr>) -> Vec<Expr> {
    let mut groups: BTreeMap<Expr, Vec<(RBig, RBig)>> = BTreeMap::new();
    let mut out = vec![];
    for f in factors {
        match f.base_power() {
            (Num(b), k) if f.is("Power") && b > RBig::ZERO => {
                let (n, letters) = k.split_number();
                let (key, n) = if letters.is_one() {
                    (k, RBig::ONE)
                } else {
                    (letters, n)
                };
                groups.entry(key).or_default().push((b, n));
            }
            _ => out.push(f),
        }
    }
    for (k, all) in groups {
        let step = all.iter().fold(RBig::ZERO, |g, p| gcd(&g, &p.1));
        let times = |n: &RBig| i64::try_from((n / &step).numerator().clone()).unwrap_or(i64::MAX);
        if all.iter().any(|p| times(&p.1).abs() > 40) {
            for (b, n) in all {
                out.insert(0, raw("Power", vec![Num(b), Num(n) * &k]));
            }
            continue;
        }
        let mut base = RBig::ONE;
        for (b, n) in &all {
            let k = times(n);
            let whole = b.pow(k.abs() as isize);
            base = if k < 0 { base / whole } else { base * whole };
        }
        let (base, step) = if base < RBig::ONE {
            (RBig::ONE / base, -step)
        } else {
            (base, step)
        };
        out.insert(0, raw("Power", vec![Num(base), Num(step) * k]));
    }
    out
}

fn show_product(e: &Expr) -> (String, u8) {
    let (n, rest) = e.split_number();
    let mut top: Vec<String> = vec![];
    let mut bottom: Vec<String> = vec![];
    let minus = negative(&n);
    let up = n.numerator().clone().abs();
    if up != IBig::ONE {
        top.push(up.to_string());
    }
    if *n.denominator() != UBig::ONE {
        bottom.push(n.denominator().to_string());
    }
    for f in join_bases(rest.factors()) {
        if f.is_one() {
            continue;
        }
        let (b, k) = f.base_power();
        match &k {
            Num(k) if negative(k) && f.is("Power") => {
                let flipped = -k.clone();
                let part = if flipped.is_one() {
                    b
                } else {
                    raw("Power", vec![b, Num(flipped)])
                };
                bottom.push(wrap(&part, TIMES + 1));
            }
            _ => top.push(wrap(&f, TIMES)),
        }
    }
    let mut out = String::from(if minus { "-" } else { "" });
    out += &if top.is_empty() {
        "1".into()
    } else {
        top.join("*")
    };
    if bottom.len() == 1 {
        out += &format!("/{}", bottom[0]);
    } else if bottom.len() > 1 {
        out += &format!("/({})", bottom.join("*"));
    }
    (out, if minus { PLUS } else { TIMES })
}
