use super::{
    eval::{Machine, uncovered},
    expr::{Expr, Num, int, list, primes, truth},
};
use anyhow::{Result, anyhow, bail, ensure};
use dashu::{
    base::{Abs, BitTest, Gcd, RemEuclid, Signed, UnsignedAbs},
    integer::{IBig, UBig},
};
use std::time::{Duration, Instant};

// Functions of plain whole numbers. A claim about every whole number is work for Z3
pub fn apply(m: &mut Machine, head: &str, args: &[Expr]) -> Option<Result<Expr>> {
    let known = [
        "GCD",
        "LCM",
        "PrimeQ",
        "FactorInteger",
        "Divisors",
        "PowerMod",
        "ModularInverse",
        "Fibonacci",
        "IntegerDigits",
        "FromDigits",
        "BitAnd",
        "BitOr",
        "BitXor",
        "BitNot",
        "BitShiftLeft",
        "BitShiftRight",
        "EvenQ",
        "OddQ",
        "Divisible",
    ];
    known.contains(&head).then(|| run(m, head, args))
}

fn plain(e: &Expr, head: &str) -> Result<IBig> {
    match e {
        Num(n) if n.is_int() => Ok(n.numerator().clone()),
        e if e.letters().is_empty() => bail!("{head} needs whole numbers, not {e}"),
        e => bail!(
            "{head} needs plain whole numbers here, not {e}. Use Z3 to ask about every whole number"
        ),
    }
}

fn write(n: IBig) -> Expr {
    Num(n.into())
}

fn size(n: &IBig) -> UBig {
    n.clone().unsigned_abs()
}

fn run(m: &mut Machine, head: &str, args: &[Expr]) -> Result<Expr> {
    if head == "FromDigits" {
        ensure!(args[0].is("List"), "FromDigits needs a list of digits");
        let base = args.get(1).map_or(Ok(IBig::from(10)), |b| plain(b, head))?;
        let mut out = IBig::ZERO;
        for d in args[0].args() {
            out = out * &base + plain(d, head)?;
        }
        return Ok(write(out));
    }
    let mut n = vec![];
    for a in args {
        n.push(plain(a, head)?);
    }
    let count = |n: &IBig| {
        let n = usize::try_from(n).ok().filter(|n| *n <= 100_000);
        n.ok_or_else(|| anyhow!("{head} covers counts from 0 to 100000 here"))
    };
    Ok(match head {
        "GCD" | "LCM" => {
            let mut out = size(&n[0]);
            for k in &n[1..] {
                let k = size(k);
                if head == "GCD" {
                    out = if out.is_zero() || k.is_zero() {
                        out + k
                    } else {
                        out.gcd(k)
                    };
                } else if out.is_zero() || k.is_zero() {
                    out = UBig::ZERO;
                } else {
                    out = &out / (&out).gcd(&k) * k;
                }
            }
            write(out.into())
        }
        "PrimeQ" => {
            let n = size(&n[0]);
            let yes = is_prime(&n);
            if yes && n.bit_len() > 81 {
                m.say("PrimeQ: it passed 13 tests. That is strong evidence, not a proof, for a number this long.".into());
            }
            truth(yes)
        }
        "FactorInteger" => {
            let mut out = vec![];
            if n[0].is_negative() {
                out.push(list(vec![int(-1), int(1)]));
            }
            if n[0].is_zero() || n[0].is_one() {
                return Ok(list(vec![list(vec![write(n[0].clone()), int(1)])]));
            }
            for (p, k) in factor(&size(&n[0]), m.seconds)? {
                out.push(list(vec![write(p.into()), int(k as i64)]));
            }
            list(out)
        }
        "Divisors" => {
            ensure!(!n[0].is_zero(), "Every number divides 0");
            let mut out = vec![UBig::ONE];
            for (p, k) in factor(&size(&n[0]), m.seconds)? {
                let old = out.clone();
                let mut times = UBig::ONE;
                for _ in 0..k {
                    times *= &p;
                    out.extend(old.iter().map(|d| d * &times));
                }
                ensure!(out.len() <= 20_000, "Too many divisors to list");
            }
            out.sort();
            list(out.into_iter().map(|d| write(d.into())).collect())
        }
        "PowerMod" | "ModularInverse" => {
            let (by, over) = if head == "PowerMod" {
                (n[1].clone(), &n[2])
            } else {
                (IBig::NEG_ONE, &n[1])
            };
            ensure!(!over.is_zero(), "{head}: cannot divide by 0");
            let over = size(over);
            let mut base = size(&(&n[0]).rem_euclid(&IBig::from(over.clone())).into());
            if by.is_negative() {
                base = inverse(&base, &over)
                    .ok_or_else(|| anyhow!("{} has no inverse for {over}", n[0]))?;
            }
            write(power(&base, &size(&by), &over).into())
        }
        "Fibonacci" => {
            let k = count(&n[0].clone().abs())?;
            let (mut a, mut b) = (IBig::ZERO, IBig::ONE);
            for _ in 0..k {
                (a, b) = (b.clone(), a + b);
            }
            write(if n[0].is_negative() && k % 2 == 0 {
                -a
            } else {
                a
            })
        }
        "IntegerDigits" => {
            let base = n.get(1).map_or(UBig::from(10u8), size);
            ensure!(base > UBig::ONE, "{head} needs a base of 2 or more");
            let mut rest = size(&n[0]);
            let mut out = vec![];
            while !rest.is_zero() {
                out.push(write((&rest % &base).into()));
                rest /= &base;
            }
            if out.is_empty() {
                out.push(int(0));
            }
            if let Some(long) = n.get(2) {
                out.resize(count(long)?, int(0));
            }
            out.reverse();
            list(out)
        }
        "BitAnd" => write(n.into_iter().reduce(|a, b| a & b).unwrap()),
        "BitOr" => write(n.into_iter().reduce(|a, b| a | b).unwrap()),
        "BitXor" => write(n.into_iter().reduce(|a, b| a ^ b).unwrap()),
        "BitNot" => write(-&n[0] - IBig::ONE),
        "BitShiftLeft" => write(n[0].clone() << n.get(1).map_or(Ok(1), count)?),
        "BitShiftRight" => write(n[0].clone() >> n.get(1).map_or(Ok(1), count)?),
        "EvenQ" => truth(!n[0].bit(0)),
        "OddQ" => truth(n[0].bit(0)),
        // Divisible
        _ => {
            if n[1].is_zero() {
                return Err(uncovered("Divisible by 0"));
            }
            truth((&n[0] % &n[1]).is_zero())
        }
    })
}

fn power(base: &UBig, by: &UBig, over: &UBig) -> UBig {
    let mut out = UBig::ONE % over;
    for i in (0..by.bit_len()).rev() {
        out = &out * &out % over;
        if by.bit(i) {
            out = out * base % over;
        }
    }
    out
}

fn inverse(a: &UBig, over: &UBig) -> Option<UBig> {
    let (mut r, mut s) = (IBig::from(over.clone()), IBig::from(a.clone()));
    let (mut x, mut y) = (IBig::ZERO, IBig::ONE);
    while !s.is_zero() {
        let q = &r / &s;
        (r, s) = (s.clone(), r - &q * s);
        (x, y) = (y.clone(), x - q * y);
    }
    r.is_one().then(|| x.rem_euclid(&IBig::from(over.clone())))
}

// Miller and Rabin's test. With these 13 it is a proof up to 3 * 10^24
fn is_prime(n: &UBig) -> bool {
    const FIRST: [u8; 13] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41];
    if *n < UBig::from(2u8) {
        return false;
    }
    for p in FIRST {
        if (n % p) == 0 {
            return *n == UBig::from(p);
        }
    }
    let less = n - UBig::ONE;
    let twos = less.trailing_zeros().unwrap();
    let odd = &less >> twos;
    'next: for p in FIRST {
        let mut x = power(&p.into(), &odd, n);
        if x.is_one() || x == less {
            continue;
        }
        for _ in 1..twos {
            x = &x * &x % n;
            if x == less {
                continue 'next;
            }
        }
        return false;
    }
    true
}

fn factor(n: &UBig, seconds: f64) -> Result<Vec<(UBig, usize)>> {
    let until = Instant::now() + Duration::from_secs_f64(seconds);
    let mut out: Vec<(UBig, usize)> = vec![];
    let mut todo = primes(n);
    while let Some((p, k)) = todo.pop() {
        if is_prime(&p) {
            match out.iter_mut().find(|o| o.0 == p) {
                Some(o) => o.1 += k,
                None => out.push((p, k)),
            }
            continue;
        }
        let part = divisor(&p, until).ok_or_else(|| {
            anyhow!("{p} has factors too large to find here. Use factorint from SymPy")
        })?;
        todo.push((&p / &part, k));
        todo.push((part, k));
    }
    out.sort();
    Ok(out)
}

// Pollard's walk. It meets a factor of 12 digits after about a million steps
fn divisor(n: &UBig, until: Instant) -> Option<UBig> {
    for start in 1u8..6 {
        let step = |x: &UBig| (x * x + UBig::from(start)) % n;
        let (mut slow, mut fast) = (UBig::from(2u8), UBig::from(2u8));
        let mut gaps = UBig::ONE;
        for i in 1..3_000_000u32 {
            slow = step(&slow);
            fast = step(&step(&fast));
            let gap = if slow > fast {
                &slow - &fast
            } else {
                &fast - &slow
            };
            if gap.is_zero() {
                break;
            }
            gaps = gaps * gap % n;
            // One shared factor for many steps saves most of the work
            if gaps.is_zero() || i % 64 == 0 {
                if gaps.is_zero() {
                    break;
                }
                if Instant::now() > until {
                    return None;
                }
                let g = (&gaps).gcd(n);
                if !g.is_one() {
                    return Some(g);
                }
            }
        }
    }
    None
}
