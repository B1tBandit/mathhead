use super::{
    expr::{Expr, Num, Str, Sym, call, int, mul, pow, raw, sym},
    parse,
};
use anyhow::{Result, bail, ensure};
use dashu::rational::RBig;

// Length, time, mass, current, temperature, amount, light, angle
type Kind = [i32; 8];
const KINDS: [&str; 8] = [
    "length",
    "time",
    "mass",
    "current",
    "temperature",
    "amount",
    "light",
    "angle",
];

// Long name, short name, size in base units as a fraction, and kind
const UNITS: [(&str, &str, i64, i64, Kind); 36] = [
    ("Meters", "m", 1, 1, [1, 0, 0, 0, 0, 0, 0, 0]),
    ("Seconds", "s", 1, 1, [0, 1, 0, 0, 0, 0, 0, 0]),
    ("Grams", "g", 1, 1000, [0, 0, 1, 0, 0, 0, 0, 0]),
    ("Amperes", "A", 1, 1, [0, 0, 0, 1, 0, 0, 0, 0]),
    ("Kelvins", "K", 1, 1, [0, 0, 0, 0, 1, 0, 0, 0]),
    ("Moles", "mol", 1, 1, [0, 0, 0, 0, 0, 1, 0, 0]),
    ("Candelas", "cd", 1, 1, [0, 0, 0, 0, 0, 0, 1, 0]),
    ("Radians", "rad", 1, 1, [0, 0, 0, 0, 0, 0, 0, 1]),
    ("Minutes", "min", 60, 1, [0, 1, 0, 0, 0, 0, 0, 0]),
    ("Hours", "h", 3600, 1, [0, 1, 0, 0, 0, 0, 0, 0]),
    ("Days", "day", 86400, 1, [0, 1, 0, 0, 0, 0, 0, 0]),
    ("Hertz", "Hz", 1, 1, [0, -1, 0, 0, 0, 0, 0, 0]),
    ("Newtons", "N", 1, 1, [1, -2, 1, 0, 0, 0, 0, 0]),
    ("Joules", "J", 1, 1, [2, -2, 1, 0, 0, 0, 0, 0]),
    ("Watts", "W", 1, 1, [2, -3, 1, 0, 0, 0, 0, 0]),
    ("Pascals", "Pa", 1, 1, [-1, -2, 1, 0, 0, 0, 0, 0]),
    ("Volts", "V", 1, 1, [2, -3, 1, -1, 0, 0, 0, 0]),
    ("Ohms", "ohm", 1, 1, [2, -3, 1, -2, 0, 0, 0, 0]),
    ("Coulombs", "C", 1, 1, [0, 1, 0, 1, 0, 0, 0, 0]),
    ("Farads", "F", 1, 1, [-2, 4, -1, 2, 0, 0, 0, 0]),
    ("Teslas", "T", 1, 1, [0, -2, 1, -1, 0, 0, 0, 0]),
    ("Henries", "H", 1, 1, [2, -2, 1, -2, 0, 0, 0, 0]),
    ("Liters", "L", 1, 1000, [3, 0, 0, 0, 0, 0, 0, 0]),
    ("Inches", "in", 254, 10000, [1, 0, 0, 0, 0, 0, 0, 0]),
    ("Feet", "ft", 3048, 10000, [1, 0, 0, 0, 0, 0, 0, 0]),
    ("Yards", "yd", 9144, 10000, [1, 0, 0, 0, 0, 0, 0, 0]),
    ("Miles", "mi", 1609344, 1000, [1, 0, 0, 0, 0, 0, 0, 0]),
    (
        "Pounds",
        "lb",
        45359237,
        100000000,
        [0, 0, 1, 0, 0, 0, 0, 0],
    ),
    (
        "Ounces",
        "oz",
        45359237,
        1600000000,
        [0, 0, 1, 0, 0, 0, 0, 0],
    ),
    ("Tonnes", "t", 1000, 1, [0, 0, 1, 0, 0, 0, 0, 0]),
    (
        "PoundsForce",
        "lbf",
        44482216152605,
        10000000000000,
        [1, -2, 1, 0, 0, 0, 0, 0],
    ),
    ("Percent", "percent", 1, 100, [0; 8]),
    ("Frames", "frame", 1, 1, [0; 8]),
    ("Bars", "bar", 100000, 1, [-1, -2, 1, 0, 0, 0, 0, 0]),
    ("Knots", "kn", 463, 900, [1, -1, 0, 0, 0, 0, 0, 0]),
    ("DimensionlessUnit", "one", 1, 1, [0; 8]),
];

const PREFIXES: [(&str, &str, isize); 12] = [
    ("Pico", "p", -12),
    ("Nano", "n", -9),
    ("Micro", "u", -6),
    ("Milli", "m", -3),
    ("Centi", "c", -2),
    ("Deci", "d", -1),
    ("Hecto", "hecto", 2),
    ("Kilo", "k", 3),
    ("Mega", "M", 6),
    ("Giga", "G", 9),
    ("Tera", "T", 12),
    ("Micro", "µ", -6),
];

fn plain(name: &str) -> Option<(Expr, Kind)> {
    let same = |long: &str| {
        let one = long.strip_suffix('s').unwrap_or(long);
        name == long
            || name == one
            || name.eq_ignore_ascii_case(long) && name.len() > 3
            || name.eq_ignore_ascii_case(one) && name.len() > 3
    };
    if matches!(name, "Degrees" | "Degree" | "deg" | "AngularDegrees") {
        return Some((sym("Pi") / int(180), UNITS[7].4));
    }
    if matches!(name, "Foot" | "Inch") {
        return plain(if name == "Foot" { "ft" } else { "in" });
    }
    for (long, short, top, bottom, kind) in UNITS {
        if same(long) || name == short {
            return Some((int(top) / int(bottom), kind));
        }
    }
    None
}

fn named(name: &str) -> Option<(Expr, Kind)> {
    if let Some(u) = plain(name) {
        return Some(u);
    }
    for (long, short, power) in PREFIXES {
        for prefix in [long, short] {
            // "min" is a minute, never a milli-inch
            if let Some(rest) = name.strip_prefix(prefix)
                && let Some((size, kind)) =
                    plain(&capital(rest, prefix.len() > 1)).or_else(|| plain(rest))
            {
                return Some((size * Num(RBig::from(10).pow(power)), kind));
            }
        }
    }
    None
}

fn capital(s: &str, long: bool) -> String {
    if !long {
        return s.into();
    }
    let mut c = s.chars();
    match c.next() {
        Some(first) => first.to_uppercase().collect::<String>() + c.as_str(),
        None => String::new(),
    }
}

// The size and kind of a unit such as "Meters"/"Seconds" or "m/s"
fn read(u: &Expr) -> Result<(Expr, Kind)> {
    match u {
        Num(_) => Ok((u.clone(), [0; 8])),
        Str(s) | Sym(s) => {
            if let Some(found) = named(s) {
                return Ok(found);
            }
            let inside = parse::parse(s)?;
            if matches!(inside, Sym(_) | Str(_)) {
                bail!("Unknown unit {s}");
            }
            read(&inside)
        }
        Expr::Call(head, args) => match &**head {
            "Times" => {
                let (mut size, mut kind) = (int(1), [0i32; 8]);
                for a in args {
                    let (s, k) = read(a)?;
                    size = size * s;
                    for i in 0..8 {
                        kind[i] = kind[i]
                            .checked_add(k[i])
                            .ok_or_else(|| anyhow::anyhow!("Unit exponent out of range"))?;
                    }
                }
                Ok((size, kind))
            }
            "Power" => {
                let (s, mut kind) = read(&args[0])?;
                // In a unit string, -2 is still Times[-1, 2].
                let exponent = args[1].swap_with(&mut |_| None);
                let Num(n) = exponent else {
                    bail!("A unit needs a numeric exponent, got {}", args[1]);
                };
                for k in &mut kind {
                    let new = RBig::from(*k) * &n;
                    ensure!(new.is_int(), "The root of a unit left a broken unit");
                    *k = super::expr::small(&new)
                        .and_then(|i| i32::try_from(i).ok())
                        .ok_or_else(|| anyhow::anyhow!("Unit exponent out of range"))?;
                }
                Ok((pow(s, Num(n)), kind))
            }
            _ => bail!("Cannot read the unit {u}"),
        },
    }
}

fn describe(k: &Kind) -> String {
    let mut out = vec![];
    for (n, name) in k.iter().zip(KINDS) {
        match n {
            0 => {}
            1 => out.push(name.to_string()),
            n => out.push(format!("{name}^{n}")),
        }
    }
    if out.is_empty() {
        "a plain number".into()
    } else {
        out.join(" ")
    }
}

fn split(e: &Expr) -> (Expr, Expr) {
    if e.is("Quantity") {
        (e.args()[0].clone(), e.args()[1].clone())
    } else {
        (e.clone(), int(1))
    }
}

pub fn quantity(value: Expr, unit: Expr) -> Result<Expr> {
    let (_, kind) = read(&unit)?;
    if kind == [0; 8] && unit.num().is_some() {
        return Ok(value * unit);
    }
    Ok(raw("Quantity", vec![value, unit]))
}

pub fn convert(q: &Expr, to: &Expr) -> Result<Expr> {
    let (value, unit) = split(q);
    let ((from, a), (size, b)) = (read(&unit)?, read(to)?);
    ensure!(
        a == b,
        "Cannot turn {unit} ({}) into {to} ({})",
        describe(&a),
        describe(&b)
    );
    Ok(raw("Quantity", vec![value * from / size, to.clone()]))
}

pub fn magnitude(q: &Expr) -> Expr {
    split(q).0
}

pub fn unit(q: &Expr) -> Expr {
    split(q).1
}

// Arithmetic that refuses to mix units
pub fn combine(head: &str, args: &[Expr]) -> Result<Expr> {
    match head {
        "Plus" | "Max" | "Min" | "Less" | "LessEqual" | "Equal" | "Unequal" => {
            let first = args.iter().find(|a| a.is("Quantity")).unwrap();
            let target = unit(first);
            let kind = read(&target)?.1;
            let mut values = vec![];
            for a in args {
                // 0 is 0 in any unit
                if a.is_zero() {
                    values.push(a.clone());
                    continue;
                }
                let k = read(&unit(a))?.1;
                ensure!(
                    k == kind,
                    "Units do not match: {first} is {} and {a} is {}",
                    describe(&kind),
                    describe(&k)
                );
                values.push(magnitude(&convert(a, &target)?));
            }
            let out = call(head, values);
            Ok(if matches!(head, "Plus" | "Max" | "Min") {
                raw("Quantity", vec![out, target])
            } else {
                out
            })
        }
        "Times" => {
            let (mut values, mut units) = (vec![], vec![]);
            for a in args {
                let (v, u) = split(a);
                values.push(v);
                units.push(u);
            }
            let u = mul(units);
            // Meters over millimeters is a plain number
            let (size, kind) = read(&u)?;
            if kind == [0; 8] && !u.is_one() {
                return Ok(mul(values) * size);
            }
            quantity(mul(values), u)
        }
        "Power" => {
            ensure!(!args[1].is("Quantity"), "A power cannot have a unit");
            let (v, u) = split(&args[0]);
            quantity(pow(v, args[1].clone()), pow(u, args[1].clone()))
        }
        "Abs" => {
            let (v, u) = split(&args[0]);
            Ok(raw("Quantity", vec![call("Abs", vec![v]), u]))
        }
        _ => {
            let mut plain = vec![];
            for a in args {
                let (v, u) = split(a);
                let (size, mut kind) = read(&u)?;
                if matches!(head, "Sin" | "Cos" | "Tan") {
                    kind[7] = 0;
                }
                ensure!(
                    kind == [0; 8],
                    "{head} needs a plain number, but {a} is {}",
                    describe(&kind)
                );
                plain.push(v * size);
            }
            Ok(call(head, plain))
        }
    }
}
