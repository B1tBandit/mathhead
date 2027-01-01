use super::{
    eval::{EACH, Machine, join, uncovered},
    expr::{Expr, Num, Sym, call, int, is_claim, raw, truth},
};
use anyhow::{Context, Result, bail, ensure};
use dashu::rational::RBig;
use std::collections::{BTreeMap, HashSet};

// Every outcome with its exact chance
type Odds = BTreeMap<Expr, RBig>;

// These need one roll for each die in them. Something like Table would have to roll again and again
const PLAIN: [&str; 39] = [
    "List",
    "Max",
    "Min",
    "And",
    "Or",
    "Not",
    "Implies",
    "Less",
    "LessEqual",
    "Greater",
    "GreaterEqual",
    "Equal",
    "Unequal",
    "SameQ",
    "UnsameQ",
    "If",
    "Piecewise",
    "Boole",
    "Clip",
    "Quotient",
    "Total",
    "Mean",
    "Median",
    "Sort",
    "Part",
    "First",
    "Last",
    "Take",
    "Drop",
    "Count",
    "MemberQ",
    "Select",
    "Map",
    "Invoke",
    "EvenQ",
    "OddQ",
    "PrimeQ",
    "Divisible",
    "N",
];

// 4d6kh3 is 4 dice with 6 sides and the best 3 count. With kl3 the lowest 3 do, which gives -3
pub fn read(text: &str) -> Result<(i64, i64, i64)> {
    let (count, rest) = text.split_once('d').context("No dice")?;
    let sides: String = rest.chars().take_while(char::is_ascii_digit).collect();
    let keep = &rest[sides.len()..];
    let (count, sides): (i64, i64) = (count.parse()?, sides.parse()?);
    let kept = if keep.is_empty() {
        count
    } else if let Some(k) = keep.strip_prefix("kh") {
        k.parse()?
    } else if let Some(k) = keep.strip_prefix("kl") {
        -k.parse::<i64>()?
    } else {
        bail!("Cannot read the dice {text}. Use 4d6, 4d6kh3 or 2d20kl1");
    };
    ensure!(
        count > 0 && sides > 0 && kept != 0 && kept.abs() <= count,
        "The dice {text} make no sense"
    );
    Ok((count, sides, kept))
}

// A roll is a letter such as 4d6kh3#12. The place in the question makes 2d6 + 2d6 two rolls, and
// keeps r = 1d20 the same roll everywhere r is used
pub fn letter(text: &str, place: usize) -> Expr {
    Sym(format!("{text}#{place}").into())
}

fn roll(e: &Expr) -> Option<&str> {
    match e {
        Sym(s) => s.split_once('#').map(|(dice, _)| dice),
        _ => None,
    }
}

pub fn has_roll(e: &Expr) -> bool {
    roll(e).is_some() || e.args().iter().any(has_roll)
}

// Stops at a roll in a place where one roll is not enough, and at one that nothing asks about
pub fn check(question: &Expr) -> Result<()> {
    fn names<'a>(e: &'a Expr, out: &mut HashSet<&'a str>) {
        if let "Set" | "SetDelayed" = e.head() {
            match &e.args()[0] {
                Sym(s) => out.insert(s),
                f => out.insert(f.head()),
            };
        }
        e.args().iter().for_each(|a| names(a, out));
    }
    let mut own = HashSet::new();
    names(question, &mut own);
    ensure!(!open(question, false, &own)?, "{ALONE}");
    Ok(())
}

pub const ALONE: &str = "A roll has no single value. Ask for Chance[2d6 >= 8] or Average[2d6]";

// Whether e has a roll that is not inside Chance or Average and has no name either
fn open(e: &Expr, asked: bool, own: &HashSet<&str>) -> Result<bool> {
    if roll(e).is_some() {
        return Ok(true);
    }
    let head = e.head();
    let asks = matches!(head, "Chance" | "Average");
    let mut found = false;
    for a in e.args() {
        found |= open(a, asked || asks, own)?;
    }
    if !found || asks {
        return Ok(false);
    }
    match head {
        "Set" if !asked => return Ok(false),
        "Set" => bail!("Name a roll before you ask about it, as in r = 1d20; Chance[r >= 10]"),
        "SetDelayed" => bail!("Dice after := are not covered here. r = 1d20 names one roll"),
        "CompoundExpression" => bail!("{ALONE}"),
        _ => {}
    }
    if !EACH.contains(&head) && !PLAIN.contains(&head) && !own.contains(head) {
        return Err(uncovered(&format!("{head} with dice in it")));
    }
    Ok(true)
}

// The total of the kept dice. Counts how many dice show each face, highest first
fn dice(count: i64, sides: i64, keep: i64) -> Result<Odds> {
    ensure!(count <= 200 && sides <= 1000, "Too many dice");
    let kept = keep.abs();
    let mut now: BTreeMap<(i64, i64, i64), RBig> = BTreeMap::from([((count, kept, 0), RBig::ONE)]);
    for i in 0..sides {
        let face = if keep > 0 { sides - i } else { i + 1 };
        let mut next: BTreeMap<(i64, i64, i64), RBig> = BTreeMap::new();
        for ((left, open, total), ways) in &now {
            let mut choose = RBig::ONE;
            for c in 0..=*left {
                if c > 0 {
                    choose = choose * RBig::from(left - c + 1) / RBig::from(c);
                }
                let used = c.min(*open);
                *next
                    .entry((left - c, open - used, total + used * face))
                    .or_default() += ways * &choose;
            }
        }
        now = next;
    }
    let all = RBig::from(sides).pow(count as isize);
    let mut out = Odds::new();
    for ((left, _, total), ways) in now {
        if left == 0 {
            *out.entry(int(total)).or_default() += ways / &all;
        }
    }
    Ok(out)
}

fn count_uses(e: &Expr, uses: &mut BTreeMap<Expr, usize>) {
    if roll(e).is_some() {
        *uses.entry(e.clone()).or_default() += 1;
    }
    e.args().iter().for_each(|a| count_uses(a, uses));
}

fn odds(m: &mut Machine, e: &Expr) -> Result<Odds> {
    if let Some(text) = roll(e) {
        let (count, sides, keep) = read(text)?;
        return dice(count, sides, keep);
    }
    let mut uses = BTreeMap::new();
    count_uses(e, &mut uses);
    if uses.is_empty() {
        return Ok(Odds::from([(m.run(e)?, RBig::ONE)]));
    }
    let mut out = Odds::new();
    // A roll that is used twice shows the same number both times
    if let Some((twice, _)) = uses.iter().find(|(_, n)| **n > 1) {
        for (v, p) in odds(m, twice)? {
            for (w, q) in odds(m, &e.swap(twice, &v))? {
                *out.entry(w).or_default() += &p * q;
            }
        }
        return Ok(out);
    }
    // From here on, no two parts share a roll
    let mut parts = BTreeMap::from([(vec![], RBig::ONE)]);
    for a in e.args() {
        let o = odds(m, a)?;
        ensure!(parts.len() * o.len() < 2_000_000, "Too many outcomes");
        let mut new = BTreeMap::new();
        for (vs, p) in &parts {
            for (v, q) in &o {
                let mut all: Vec<Expr> = vs.clone();
                all.push(v.clone());
                *new.entry(fold(e.head(), all)).or_default() += p * q;
            }
        }
        parts = new;
    }
    for (vs, p) in parts {
        *out.entry(finish(m, e.head(), vs)?).or_default() += p;
    }
    Ok(out)
}

// Sums can add up as they go, which keeps the number of outcomes small
fn fold(head: &str, all: Vec<Expr>) -> Vec<Expr> {
    match head {
        "Plus" | "Times" | "Max" | "Min" if all.iter().all(|a| a.num().is_some()) => {
            vec![call(head, all)]
        }
        "And" | "Or" if all.iter().all(is_settled) => vec![join(head, all)],
        _ => all,
    }
}

fn is_settled(e: &Expr) -> bool {
    e.is_sym("True") || e.is_sym("False")
}

fn finish(m: &mut Machine, head: &str, v: Vec<Expr>) -> Result<Expr> {
    // There can be many thousands of these, and they need no more than a look
    match (head, &v[..]) {
        ("Plus" | "Times" | "Max" | "Min", [Num(_)]) => Ok(v[0].clone()),
        ("Less", [Num(a), Num(b)]) => Ok(truth(a < b)),
        ("LessEqual", [Num(a), Num(b)]) => Ok(truth(a <= b)),
        ("Equal", [Num(a), Num(b)]) => Ok(truth(a == b)),
        ("Unequal", [Num(a), Num(b)]) => Ok(truth(a != b)),
        _ => m.run(&raw(head, v)),
    }
}

pub fn chance(m: &mut Machine, e: &Expr) -> Result<Expr> {
    ensure!(
        has_roll(e),
        "There are no dice in this. Write them as in Chance[1d20 + 5 >= 15]"
    );
    let o = odds(m, e)?;
    if let Some(open) = o.keys().find(|k| is_claim(k)) {
        bail!("Whether {open} holds is not known");
    }
    if o.keys().all(is_settled) {
        return Ok(Num(o.get(&truth(true)).cloned().unwrap_or_default()));
    }
    let rows = o.into_iter().map(|(v, p)| raw("List", vec![v, Num(p)]));
    Ok(raw("List", rows.collect()))
}

pub fn mean(m: &mut Machine, e: &Expr) -> Result<Expr> {
    ensure!(
        has_roll(e),
        "There are no dice in this. The average of a list is Mean[{{1, 2, 3}}]"
    );
    let mut parts = vec![];
    for (v, p) in odds(m, e)? {
        parts.push(m.apply("Times", vec![v, Num(p)])?);
    }
    m.apply("Plus", parts)
}
