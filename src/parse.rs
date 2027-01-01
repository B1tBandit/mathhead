use super::{
    chance,
    expr::{Expr, Name, call, int, list, ratio, raw, sym, true_or_false},
    limits::TOKENS,
};
use anyhow::{Result, anyhow, bail, ensure};
use dashu::{integer::IBig, rational::RBig};
use std::collections::HashSet;

// Reads Wolfram text, and formulas as SymPy, Python, JavaScript, C, shaders and Rust write them.
// Code that would turn into letters that multiply is read the way its language means it, or refused
#[derive(Clone, PartialEq, Debug)]
enum Token {
    Number(RBig),
    Word(String),
    Text(String),
    Dice(String),
    Mark(&'static str),
    End,
}
use Token::*;

const DECLARES: [&str; 8] = [
    "let", "mut", "const", "var", "static", "float", "double", "auto",
];

// (double)x is still x. (int)x cuts off what comes after the point
const REAL_TYPES: [&str; 2] = ["float", "double"];
const WHOLE_TYPES: [&str; 12] = [
    "int", "long", "short", "char", "unsigned", "signed", "uint", "size_t", "int32_t", "uint32_t",
    "int64_t", "uint64_t",
];

// What comes in front of a name, as in math.sqrt, np.pi and f64::max
const MODULES: [&str; 6] = ["math", "Math", "np", "numpy", "f32", "f64"];

// Functions whose name is also common for a value, such as a damping or a step size
const LETTERS: [&str; 8] = ["gamma", "zeta", "step", "sec", "min", "max", "sign", "frac"];

#[derive(Clone)]
struct Spot {
    token: Token,
    at: usize,
    // No space before it
    tight: bool,
}

const MARKS: [&str; 53] = [
    "===", "=!=", "//.", "/.", "/;", "/@", "//", "@@", "->", ":>", ":=", "<=", ">=", "==", "!=",
    "&&", "||", "**", "<", ">", "+", "-", "*", "/", "^", "=", "!", "@", "&", "#", "'", ".", ",",
    ";", "(", ")", "[", "]", "{", "}", "_", "∈", "≤", "≥", "≠", "∧", "∨", "·", "×", "|", "~", "?",
    ":",
];

// Names used with round brackets, next to the Wolfram ones
const NAMES: [(&str, &str); 97] = [
    ("sin", "Sin"),
    ("cos", "Cos"),
    ("tan", "Tan"),
    ("asin", "ArcSin"),
    ("acos", "ArcCos"),
    ("atan", "ArcTan"),
    ("sinh", "Sinh"),
    ("cosh", "Cosh"),
    ("tanh", "Tanh"),
    ("asinh", "ArcSinh"),
    ("acosh", "ArcCosh"),
    ("atanh", "ArcTanh"),
    ("exp", "Exp"),
    ("log", "Log"),
    ("ln", "Log"),
    ("sqrt", "Sqrt"),
    ("abs", "Abs"),
    ("sign", "Sign"),
    ("floor", "Floor"),
    ("ceil", "Ceiling"),
    ("ceiling", "Ceiling"),
    ("max", "Max"),
    ("min", "Min"),
    ("erf", "Erf"),
    ("erfc", "Erfc"),
    ("gamma", "Gamma"),
    ("factorial", "Factorial"),
    ("binomial", "Binomial"),
    ("zeta", "Zeta"),
    ("Exp", "Exp"),
    ("Log", "Log"),
    ("Sqrt", "Sqrt"),
    ("Sin", "Sin"),
    ("Cos", "Cos"),
    ("Tan", "Tan"),
    ("Abs", "Abs"),
    ("Max", "Max"),
    ("Min", "Min"),
    ("Mod", "Mod"),
    ("Piecewise", "Piecewise"),
    ("atan2", "atan2"),
    ("Heaviside", "HeavisideTheta"),
    ("ArcTan", "ArcTan"),
    ("ArcSin", "ArcSin"),
    ("ArcCos", "ArcCos"),
    ("Tanh", "Tanh"),
    ("Sinh", "Sinh"),
    ("Cosh", "Cosh"),
    ("sec", "Sec"),
    ("csc", "Csc"),
    ("cot", "Cot"),
    ("asec", "ArcSec"),
    ("acsc", "ArcCsc"),
    ("acot", "ArcCot"),
    ("acoth", "ArcCoth"),
    ("gcd", "GCD"),
    ("lcm", "LCM"),
    ("isprime", "PrimeQ"),
    ("factorint", "FactorInteger"),
    ("apart", "Apart"),
    ("collect", "Collect"),
    ("log2", "Log2"),
    ("log10", "Log10"),
    ("log1p", "log1p"),
    ("ln_1p", "log1p"),
    ("expm1", "expm1"),
    ("exp_m1", "expm1"),
    ("exp2", "exp2"),
    ("exp10", "exp10"),
    ("pow", "pow"),
    ("powf", "pow"),
    ("powi", "pow"),
    ("cbrt", "cbrt"),
    ("hypot", "hypot"),
    ("fabs", "Abs"),
    ("signum", "Sign"),
    ("fmod", "fmod"),
    ("mod", "Mod"),
    ("rem_euclid", "Mod"),
    ("rint", "Round"),
    ("round_ties_even", "Round"),
    ("trunc", "trunc"),
    ("fract", "fract"),
    ("frac", "fract"),
    ("fmin", "Min"),
    ("fmax", "Max"),
    ("tgamma", "Gamma"),
    ("clamp", "clamp"),
    ("saturate", "saturate"),
    ("mix", "mix"),
    ("lerp", "mix"),
    ("step", "step"),
    ("smoothstep", "smoothstep"),
    ("recip", "recip"),
    ("mul_add", "mul_add"),
    ("fma", "mul_add"),
    ("to_radians", "to_radians"),
];

// More of them from Python, NumPy and SymPy. Some are everyday words, so power (x) with a space still multiplies
const CALLS: [(&str, &str); 33] = [
    ("to_degrees", "to_degrees"),
    ("radians", "to_radians"),
    ("degrees", "to_degrees"),
    ("deg2rad", "to_radians"),
    ("rad2deg", "to_degrees"),
    ("arcsin", "ArcSin"),
    ("arccos", "ArcCos"),
    ("arctan", "ArcTan"),
    ("arctan2", "atan2"),
    ("arcsinh", "ArcSinh"),
    ("arccosh", "ArcCosh"),
    ("arctanh", "ArcTanh"),
    ("absolute", "Abs"),
    ("maximum", "Max"),
    ("minimum", "Min"),
    ("clip", "clamp"),
    ("where", "where"),
    ("power", "pow"),
    ("square", "square"),
    ("comb", "Binomial"),
    ("Rational", "Divide"),
    ("roundf", "round_away"),
    ("float", "same"),
    ("double", "same"),
    ("And", "And"),
    ("Or", "Or"),
    ("Not", "Not"),
    ("Eq", "Eq"),
    ("Ne", "Ne"),
    ("Lt", "Lt"),
    ("Le", "Le"),
    ("Gt", "Gt"),
    ("Ge", "Ge"),
];

fn look_up(names: &[(&str, &'static str)], name: &str) -> Option<&'static str> {
    names.iter().find(|n| n.0 == name).map(|n| n.1)
}

// x² is a power of x, not a letter with that name
fn in_a_name(c: char) -> bool {
    c.is_alphanumeric() && !matches!(c, '¹' | '²' | '³' | '⁰'..='ⁿ')
}

// Marks that hold on tighter than &&
const BINDS: [&str; 11] = [
    "==", "!=", "<", "<=", ">", ">=", "===", "=!=", "∈", "*", "/",
];

// Whether a value can begin with this
fn starts(token: &Token) -> bool {
    match token {
        Mark(m) => matches!(*m, "(" | "{" | "-" | "+" | "!" | "~" | "not" | "#"),
        End => false,
        _ => true,
    }
}

// What to write for a word that stands between two values. As a letter it would multiply them
fn between(word: &str) -> Option<&'static str> {
    Some(match word {
        "in" | "is" => "x == 1 || x == 2",
        "xor" => "BitXor[a, b]",
        "div" => "Quotient[a, b]",
        _ => return None,
    })
}

// i32, u8 and the like
fn whole_type(name: &str) -> bool {
    name.strip_prefix(['i', 'u'])
        .is_some_and(|n| matches!(n, "8" | "16" | "32" | "64" | "128" | "size"))
}

// The base of 0xFF, 0b101 and 0o17
fn base(text: &[char]) -> Option<u32> {
    let base = match text {
        ['0', 'x' | 'X', ..] => 16,
        ['0', 'b' | 'B', ..] => 2,
        ['0', 'o' | 'O', ..] => 8,
        _ => return None,
    };
    text.get(2)?.is_digit(base).then_some(base)
}

fn scan(text: &str) -> Result<Vec<Spot>> {
    let chars: Vec<char> = text.chars().collect();
    let mut out = vec![];
    let mut i = 0;
    let mut tight = false;
    let (mut depth, mut line) = (0, false);
    while i < chars.len() {
        ensure!(out.len() < TOKENS, "The question is too long");
        let c = chars[i];
        let start = i;
        if c.is_whitespace() {
            tight = false;
            line |= c == '\n';
            i += 1;
            continue;
        }
        if c == '(' && chars.get(i + 1) == Some(&'*') {
            while i < chars.len() && !(chars[i] == '*' && chars.get(i + 1) == Some(&')')) {
                i += 1;
            }
            i += 2;
            tight = false;
            continue;
        }
        ensure!(
            c != '/' || chars.get(i + 1) != Some(&'*'),
            "Leave comments out, or write them as (* note *)"
        );
        let digit = |i: usize| chars.get(i).is_some_and(|d| d.is_ascii_digit());
        let token = if let Some(base) = base(&chars[i..]) {
            while i < chars.len() && (in_a_name(chars[i]) || chars[i] == '_') {
                i += 1;
            }
            let digits: String = chars[start + 2..i].iter().filter(|c| **c != '_').collect();
            let n = IBig::from_str_radix(&digits, base)
                .map_err(|_| anyhow!("Cannot read the number {}", typed(&chars[start..i])))?;
            Number(n.into())
        } else if digit(i) || c == '.' && digit(i + 1) {
            // 1_000_000 as Python and Rust write it
            let more = |i: usize| digit(i) || chars.get(i) == Some(&'_') && digit(i + 1);
            while more(i) {
                i += 1;
            }
            let whole: String = chars[start..i].iter().filter(|c| **c != '_').collect();
            // 4d6kh3 is the best 3 of four six-sided dice
            if chars.get(i) == Some(&'d') && chars.get(i + 1).is_some_and(|d| d.is_ascii_digit()) {
                let rest: String = chars[i + 1..]
                    .iter()
                    .take_while(|c| c.is_ascii_alphanumeric())
                    .collect();
                i += 1 + rest.len();
                Dice(format!("{whole}d{rest}"))
            } else {
                let mut decimal = chars.get(i) == Some(&'.');
                if decimal {
                    i += 1;
                    while more(i) {
                        i += 1;
                    }
                }
                let mut digits: String = chars[start..i].iter().filter(|c| **c != '_').collect();
                if digits.ends_with('.') {
                    digits.pop();
                }
                if digits.starts_with('.') {
                    digits.insert(0, '0');
                }
                let mut n = RBig::from_str_decimal(&digits)
                    .map_err(|_| anyhow!("Cannot read the number {digits}"))?;
                // 1e-9 and Wolfram's 1*^-9
                let mark = match (chars.get(i), chars.get(i + 1)) {
                    (Some('*'), Some('^')) => 2,
                    (Some('e' | 'E'), Some(d)) if d.is_ascii_digit() => 1,
                    (Some('e' | 'E'), Some('+' | '-'))
                        if chars.get(i + 2).is_some_and(|d| d.is_ascii_digit()) =>
                    {
                        1
                    }
                    _ => 0,
                };
                if mark > 0 {
                    ensure!(
                        chars[i] != 'E',
                        "{digits}E is unclear. Write 1e-9 for a power of ten, or 2*E for 2 times 2.718"
                    );
                    decimal = true;
                    i += mark;
                    let from = i;
                    if matches!(chars.get(i), Some('+' | '-')) {
                        i += 1;
                    }
                    while i < chars.len() && chars[i].is_ascii_digit() {
                        i += 1;
                    }
                    let power: isize = chars[from..i].iter().collect::<String>().parse()?;
                    ensure!(power.abs() < 5000, "The power of ten is too large");
                    n *= RBig::from(10).pow(power);
                }
                // The type at the end of a Rust number
                let rest: String = chars[i..chars.len().min(i + 4)].iter().collect();
                for end in ["_f32", "_f64", "f32", "f64"] {
                    if rest.starts_with(end) {
                        i += end.len();
                        break;
                    }
                }
                let tail: String = chars[i..]
                    .iter()
                    .take_while(|c| in_a_name(**c) || **c == '_')
                    .collect();
                let number = typed(&chars[start..i]);
                ensure!(
                    !whole_type(tail.trim_start_matches('_')),
                    "{number}{tail} is a whole number in Rust, where 7/2 is 3. Here 7/2 is 3.5, so write {number}"
                );
                // C writes 0.5f for a float
                ensure!(
                    !decimal || !matches!(&*tail, "f" | "F"),
                    "{number}{tail} is unclear. Write {number} for the number, or {number}*{tail} to multiply"
                );
                Number(n)
            }
        } else if c.is_alphabetic() || c == '$' {
            if c == 'π' {
                i += 1;
                Word("Pi".into())
            } else {
                while i < chars.len() && (in_a_name(chars[i]) || chars[i] == '$') {
                    i += 1;
                }
                // SymPy and C allow x_0. In Wolfram x_ is a pattern
                while i + 1 < chars.len()
                    && chars[i] == '_'
                    && (chars[i + 1].is_ascii_digit()
                        || chars[i + 1].is_lowercase()
                        || chars[i + 1].is_uppercase()
                            && !chars[start..i].iter().any(|c| c.is_lowercase()))
                {
                    i += 1;
                    while i < chars.len() && in_a_name(chars[i]) {
                        i += 1;
                    }
                }
                // Only the last part of std::f64::consts::PI and math.pi counts
                let mut name = typed(&chars[start..i]);
                let mut module = String::new();
                loop {
                    let known = MODULES.contains(&&*name);
                    let skip = match chars.get(i) {
                        Some(':') if chars.get(i + 1) == Some(&':') => 2,
                        Some('.') if known => 1,
                        _ => break,
                    };
                    let from = i + skip;
                    if !chars.get(from).is_some_and(|c| c.is_alphabetic()) {
                        break;
                    }
                    module = if known { name } else { String::new() };
                    i = from;
                    while i < chars.len() && (in_a_name(chars[i]) || chars[i] == '_') {
                        i += 1;
                    }
                    name = typed(&chars[from..i]);
                }
                // (* starts a note
                let call = chars.get(i) == Some(&'(') && chars.get(i + 1) != Some(&'*');
                let token = word(&module, name, call);
                // A letter called nan would give an answer
                ensure!(
                    module.is_empty() || call || matches!(&token, Word(w) if constant(w).is_some()),
                    "{} is not covered here",
                    typed(&chars[start..i])
                );
                token
            }
        } else if c == '∞' {
            i += 1;
            Word("Infinity".into())
        } else if c == '"' {
            i += 1;
            while i < chars.len() && chars[i] != '"' {
                i += 1;
            }
            ensure!(i < chars.len(), "A quote is not closed");
            i += 1;
            Text(chars[start + 1..i - 1].iter().collect())
        } else if c == '\\' && chars.get(i + 1) == Some(&'[') {
            // \[Alpha] and friends
            i += 2;
            while i < chars.len() && chars[i] != ']' {
                i += 1;
            }
            let name: String = chars[start + 2..i.min(chars.len())].iter().collect();
            i += 1;
            match &*name {
                "Infinity" | "Pi" => Word(name),
                "Element" => Mark("∈"),
                "Distributed" => Mark("≈"),
                "Conditioned" => Mark("∣"),
                "LessEqual" => Mark("<="),
                "GreaterEqual" => Mark(">="),
                "And" => Mark("&&"),
                "Or" => Mark("||"),
                _ => Word(name.to_lowercase()),
            }
        } else {
            let rest: String = chars[i..chars.len().min(i + 3)].iter().collect();
            ensure!(
                c != '%',
                "% differs between languages below 0. Write Mod[a, b] for Python's, or fmod(a, b) for the one in C and Rust"
            );
            let Some(mark) = MARKS.iter().find(|m| rest.starts_with(**m)) else {
                bail!("Cannot read {c:?} at position {}", i + 1);
            };
            i += mark.chars().count();
            Mark(match *mark {
                "≤" => "<=",
                "≥" => ">=",
                "≠" => "!=",
                "∧" => "&&",
                "∨" => "||",
                "·" | "×" => "*",
                "**" => "^",
                m => m,
            })
        };
        // A line that is complete ends there, as in Wolfram. #^2 & is complete, and (x > 0) & is not
        let ended = match out.last().map(|s: &Spot| &s.token) {
            Some(Mark("&")) => {
                let mut line = out.iter().rev().take_while(|s| s.token != Mark(";"));
                line.any(|s| s.token == Mark("#"))
            }
            Some(Mark(m)) => matches!(*m, ")" | "]" | "}" | "!" | "'" | "_" | "#"),
            last => last.is_some(),
        };
        if line && depth == 0 && ended && token != Mark(";") {
            let opens = matches!(token, Mark("(" | "{" | "#" | "_" | "~" | "not" | "if"))
                || !matches!(token, Mark(_));
            ensure!(
                opens,
                "A line starts with {}. Put that at the end of the line before it, or use brackets",
                typed(&chars[start..i])
            );
            out.push(Spot {
                token: Mark(";"),
                at: start + 1,
                tight: false,
            });
        }
        line = false;
        match token {
            Mark("(" | "[" | "{") => depth += 1,
            Mark(")" | "]" | "}") => depth -= 1,
            _ => {}
        }
        out.push(Spot {
            token,
            at: start + 1,
            tight,
        });
        tight = true;
    }
    out.push(Spot {
        token: End,
        at: chars.len() + 1,
        tight: false,
    });
    no_bar_in_a_chance(&out)?;
    only_real_dice(out)
}

fn typed(text: &[char]) -> String {
    text.iter().collect()
}

// A name as it was meant, with what comes in front of it taken off
fn word(module: &str, name: String, call: bool) -> Token {
    let inside = !module.is_empty();
    match &*name {
        // f64::round(x) is x.round(), which is not how Python rounds
        _ if call && matches!(module, "f32" | "f64") => Word(format!("f64::{name}")),
        "e" if inside => Word("E".into()),
        "tau" if inside => Word("TAU".into()),
        "inf" | "INFINITY" if inside => Word("Infinity".into()),
        "true" => Word("True".into()),
        "false" => Word("False".into()),
        "and" => Mark("&&"),
        "or" => Mark("||"),
        "not" => Mark("not"),
        "if" => Mark("if"),
        "else" => Mark("else"),
        _ => Word(name),
    }
}

// The chance of A | B is A given B. Read as or, it would give another number
fn no_bar_in_a_chance(all: &[Spot]) -> Result<()> {
    const CHANCES: [&str; 4] = ["Chance", "Average", "Probability", "Expectation"];
    let mut depth = 0;
    for pair in all.windows(2) {
        let opens = matches!(&pair[0].token, Word(w) if CHANCES.contains(&&**w));
        match pair[1].token {
            Mark("[") if depth > 0 || opens => depth += 1,
            Mark("]") if depth > 0 => depth -= 1,
            Mark("|") if depth > 0 => bail!(
                "| in a chance usually means given. Write \\[Conditioned] for that, or || for or"
            ),
            _ => {}
        }
    }
    Ok(())
}

// 2d6 is dice in a question that asks for Chance or Average. Anywhere else it is 2 times d6
fn only_real_dice(all: Vec<Spot>) -> Result<Vec<Spot>> {
    let next_to = |word: &dyn Fn(&str) -> bool, marks: &[&str]| {
        all.windows(2).any(|s| {
            matches!((&s[0].token, &s[1].token), (Word(w), Mark(m)) if word(w) && marks.contains(m))
        })
    };
    let asks = next_to(&|w| w == "Chance" || w == "Average", &["["]);
    let mut out: Vec<Spot> = vec![];
    for s in &all {
        match &s.token {
            Dice(d) if asks => {
                chance::read(d)?;
            }
            Dice(d) => {
                let (count, name) = d.split_at(d.find('d').unwrap());
                ensure!(
                    !name.contains('k'),
                    "{d} is a roll. Ask for Chance[{d} >= 15] or Average[{d}]"
                );
                out.push(Spot {
                    token: Number(IBig::from_str_radix(count, 10)?.into()),
                    ..*s
                });
                out.push(Spot {
                    token: Word(name.into()),
                    at: s.at,
                    tight: true,
                });
                continue;
            }
            // d20 for one die. With a space, 2 d6 could be two dice or twice one die
            Word(w) if asks && a_die(w) && !next_to(&|other| other == w, &["=", ":="]) => {
                bail!("Write 1{w} for one die, and 2{w} without a space for two")
            }
            Mark("!") if matches!(out.last(), Some(Spot { token: Dice(_), .. })) => {
                bail!(
                    "! after dice can mean that they explode. Write Factorial[1d6] for a factorial"
                )
            }
            _ => {}
        }
        out.push(s.clone());
    }
    Ok(out)
}

fn a_die(word: &str) -> bool {
    let sides = word.strip_prefix('d').unwrap_or_default();
    !sides.is_empty() && sides.chars().all(|c| c.is_ascii_digit())
}

pub fn parse(text: &str) -> Result<Expr> {
    let spots = scan(text)?;
    // f[x], but not the part v[[1]]
    let functions = spots
        .windows(3)
        .filter_map(|s| match &s[0].token {
            Word(w) if s[1].tight && s[1].token == Mark("[") && s[2].token != Mark("[") => {
                Some(w.clone())
            }
            _ => None,
        })
        .collect();
    // f = #^2 & makes f a function too
    let set = spots
        .windows(2)
        .filter_map(|s| match (&s[0].token, &s[1].token) {
            (Word(w), Mark("=" | ":=")) => Some(w.clone()),
            _ => None,
        })
        .collect();
    let mut p = Parser {
        spots,
        functions,
        set,
        i: 0,
    };
    let e = p.expr(0)?;
    if *p.peek() != End {
        bail!(
            "Did not expect {} at position {}",
            p.name(),
            p.spots[p.i].at
        );
    }
    ensure!(
        !e.has_head(&["Pair"]),
        "Cannot read a call with round brackets here. Wolfram writes f[a, b], and only common names such as pow(a, b) also work"
    );
    ensure!(
        !stray_bar(&e),
        "| between numbers works on bits. Write BitOr[a, b] for that, || between two claims, or Abs[x] for |x|"
    );
    ensure!(
        !stray_slot(&e),
        "# is the input of a function such as #^2 &. Leave comments out, or write them as (* note *)"
    );
    Ok(e)
}

// x = 5 # width has a comment, and # width is not a product
fn stray_slot(e: &Expr) -> bool {
    match e.head() {
        "Slot" => true,
        "Function" => false,
        _ => e.args().iter().any(stray_slot),
    }
}

// 1 | 2 is a choice in a pattern and in Element[a | b, Reals]. Anywhere else code means bits by it
fn stray_bar(e: &Expr) -> bool {
    let args = e.args();
    match e.head() {
        "Alternatives" => true,
        "Element" | "Rule" => args.iter().skip(1).any(stray_bar),
        "Count" | "Cases" | "MemberQ" | "FreeQ" => args.iter().take(1).any(stray_bar),
        _ => args.iter().any(stray_bar),
    }
}

fn either(head: &str, a: Expr, b: Expr) -> Expr {
    let mut args = vec![];
    for part in [a, b] {
        if part.is(head) {
            args.extend(part.args().to_vec());
        } else {
            args.push(part);
        }
    }
    raw(head, args)
}

struct Parser {
    spots: Vec<Spot>,
    functions: HashSet<String>,
    set: HashSet<String>,
    i: usize,
}

impl Parser {
    fn peek(&self) -> &Token {
        &self.spots[self.i].token
    }

    fn next(&mut self) -> Token {
        let t = self.spots[self.i].token.clone();
        if self.i + 1 < self.spots.len() {
            self.i += 1;
        }
        t
    }

    fn at(&self, mark: &str) -> bool {
        matches!(self.peek(), Mark(m) if *m == mark)
    }

    fn name(&self) -> String {
        match self.peek() {
            End => "the end".into(),
            Mark(m) => format!("{m:?}"),
            Word(w) => w.clone(),
            Number(n) => n.to_string(),
            Text(t) => format!("{t:?}"),
            Dice(d) => d.clone(),
        }
    }

    fn expect(&mut self, mark: &str) -> Result<()> {
        if !self.at(mark) {
            bail!(
                "Expected {mark:?} but found {} at position {}",
                self.name(),
                self.spots[self.i].at
            );
        }
        self.next();
        Ok(())
    }

    fn items(&mut self, close: &str) -> Result<Vec<Expr>> {
        let mut out = vec![];
        if self.at(close) {
            self.next();
            return Ok(out);
        }
        loop {
            out.push(self.expr(0)?);
            if self.at(",") {
                self.next();
                continue;
            }
            self.expect(close)?;
            return Ok(out);
        }
    }

    fn first(&mut self) -> Result<Expr> {
        let place = self.spots[self.i].at;
        Ok(match self.next() {
            Number(n) => Expr::Num(n),
            Text(t) => Expr::Str(t.as_str().into()),
            Dice(d) => chance::letter(&d, place),
            Word(w) => {
                if self.at("_") && self.spots[self.i].tight {
                    self.next();
                    return self.pattern(&w);
                }
                // let y: f32 = and float y = set a value, as Rust, JavaScript, C and shaders write it
                if DECLARES.contains(&&*w) && matches!(self.peek(), Word(_)) {
                    let name = self.first()?;
                    if self.at(":") {
                        self.next();
                        self.next();
                    }
                    return Ok(name);
                }
                // return -x, but return - 1 takes 1 away from a letter with that name
                let gives = match self.peek() {
                    Mark("-") => !self.spots[self.i].tight && self.spots[self.i + 1].tight,
                    Mark(m) => matches!(*m, "(" | "!" | "~" | "not"),
                    End => false,
                    _ => true,
                };
                if w == "return" && gives {
                    return self.expr(2);
                }
                if self.at("(") && w == "round" {
                    bail!(
                        "round(x) sends 2.5 to 2 in Python and to 3 in C. Write Round[x] or Floor[x + 1/2]"
                    );
                }
                let touches = self.at("(") && self.spots[self.i].tight;
                // C's sqrtf(x) is sqrt(x) in 32-bit. Its modf is not a mod
                let short = w.strip_suffix('f').filter(|n| touches && *n != "mod");
                let known = match w.strip_prefix("f64::") {
                    Some(name) => method(name),
                    None => look_up(&NAMES, &w).or_else(|| short.and_then(|n| look_up(&NAMES, n))),
                };
                let call = if touches { look_up(&CALLS, &w) } else { None };
                if let Some(head) = known.or(call)
                    && self.at("(")
                {
                    self.next();
                    let mut args = self.items(")")?;
                    // SymPy writes log(x, base), and shaders write atan(y, x)
                    if head == "Log" {
                        args.reverse();
                    }
                    let head = if w == "atan" && args.len() == 2 {
                        "atan2"
                    } else {
                        head
                    };
                    return code_call(head, args);
                }
                if let Some(value) = constant(&w) {
                    return Ok(value);
                }
                ensure!(
                    !touches || !self.functions.contains(&w),
                    "{w} is a function in this question, so write {w}[...] with square brackets"
                );
                ensure!(
                    !touches || !WHOLE_TYPES.contains(&&*w),
                    "{w}(...) is not covered here. Write trunc(x) to cut off what comes after the point"
                );
                // x(x + 1) multiplies. sigmoid(0) is a call, and as a product it would come to 0
                ensure!(
                    !touches || w.chars().filter(|c| c.is_alphabetic()).count() < 2,
                    "Cannot read {w}(...). Write the formula out, use square brackets for a Wolfram name, or write {w}*(...) to multiply"
                );
                // The same goes for cos 0 and sin^2(x)
                ensure!(
                    known.is_none()
                        || LETTERS.contains(&&*w)
                        || !matches!(self.peek(), Word(_) | Number(_) | Mark("^")),
                    "{w} needs its input in brackets right after it, as in sin(x)^2 or mod(7, 3)"
                );
                sym(&w)
            }
            Mark("if") => bail!(
                "An if statement is not covered here. Write a if x > 0 else b, or x > 0 ? a : b"
            ),
            Mark("(") => {
                if let Some(kind) = self.cast() {
                    ensure!(
                        REAL_TYPES.contains(&&*kind),
                        "({kind}) is not covered here. Write trunc(x) to cut off what comes after the point"
                    );
                    return self.first();
                }
                let mut items = self.items(")")?;
                match items.len() {
                    0 => bail!("Empty brackets at position {place}"),
                    1 => items.pop().unwrap(),
                    // A Python pair, as in Piecewise((a, x > 0), (b, True))
                    _ => raw("Pair", items),
                }
            }
            Mark("{") => list(self.items("}")?),
            Mark("-") => {
                let e = self.expr(48)?;
                raw("Times", vec![int(-1), e])
            }
            Mark("+") => self.expr(48)?,
            Mark("not") => raw("Not", vec![self.expr(23)?]),
            Mark("!") => {
                let e = self.expr(48)?;
                // C takes !a > b as (!a) > b, and Wolfram as !(a > b)
                ensure!(
                    !starts(self.peek()) && !matches!(self.peek(), Mark(m) if BINDS.contains(m)),
                    "Languages read this ! differently. Put brackets after it, as in !(a > b)"
                );
                raw("Not", vec![e])
            }
            // NumPy means not by it. C and Python turn a true claim into -2, which still counts as true
            Mark("~") => {
                bail!("~ flips bits in code. Write BitNot[a] for that, or ! in front of a claim")
            }
            Mark("|") => bail!("Write Abs[x] for |x|"),
            Mark("//") => bail!("Leave comments out, or write them as (* note *)"),
            Mark("#") => match self.peek() {
                Number(n) if self.spots[self.i].tight => {
                    let n = n.clone();
                    self.next();
                    raw("Slot", vec![Expr::Num(n)])
                }
                _ => raw("Slot", vec![int(1)]),
            },
            Mark("_") => self.pattern("_")?,
            End => bail!("The text ends too early"),
            Mark(m) => bail!("Did not expect {m:?} at position {place}"),
        })
    }

    // The type of a cast such as (double)x or (unsigned int)x, with the reader moved past it
    fn cast(&mut self) -> Option<String> {
        let mut end = self.i;
        let mut kind = None;
        while let Word(w) = &self.spots[end].token
            && (REAL_TYPES.contains(&&**w) || WHOLE_TYPES.contains(&&**w))
        {
            kind = Some(w.clone());
            end += 1;
        }
        let next = self.spots.get(end + 1)?;
        if self.spots[end].token != Mark(")") || !starts(&next.token) {
            return None;
        }
        if kind.is_some() {
            self.i = end + 1;
        }
        kind
    }

    // What follows the _ in x_, x_Integer and x_?test
    fn pattern(&mut self, name: &str) -> Result<Expr> {
        ensure!(
            !self.at("_"),
            "A pattern with __ is not covered here. Name each input, as in f[x_, y_]"
        );
        let mut parts = vec![sym(name)];
        if let Word(kind) = self.peek()
            && self.spots[self.i].tight
        {
            parts.push(sym(kind));
            self.next();
        }
        let all = raw("Pattern", parts);
        if !self.at("?") {
            return Ok(all);
        }
        self.next();
        let test = self.first()?;
        Ok(raw(
            "Condition",
            vec![all, raw("Invoke", vec![test, sym(name)])],
        ))
    }

    fn expr(&mut self, need: u8) -> Result<Expr> {
        let mut left = self.first()?;
        loop {
            let tight = self.spots[self.i].tight;
            // n as f64 is still n
            if let Word(w) = self.peek()
                && w == "as"
                && let Word(kind) = &self.spots[self.i + 1].token
                && (matches!(&**kind, "f32" | "f64") || whole_type(kind))
            {
                ensure!(
                    !whole_type(kind),
                    "as {kind} is not covered here. Write trunc(x) to cut off what comes after the point"
                );
                self.i += 2;
                continue;
            }
            // 3 in {1, 2} is a question, not 3 times in
            if let Word(w) = self.peek()
                && let Some(instead) = between(w)
                && let Spot { token, tight, .. } = &self.spots[self.i + 1]
                && (*token == Mark("[") && !tight
                    || starts(token) && !matches!(token, Mark("-" | "+" | "!" | "~" | "#")))
            {
                bail!("{w:?} between two values is not covered here. Write {instead}");
            }
            let mark = match self.peek() {
                End => return Ok(left),
                Mark(m) => *m,
                // Two things side by side multiply
                _ => "",
            };
            // Rust writes x.sin() and x.powi(2)
            if mark == "."
                && tight
                && let [a, b] = [
                    &self.spots[self.i + 1],
                    &self.spots[(self.i + 2).min(self.spots.len() - 1)],
                ]
                && a.tight
                && b.tight
                && b.token == Mark("(")
                && let Word(w) = &a.token
                && let Some(head) = method(w)
            {
                let w = w.clone();
                self.i += 3;
                let rest = self.items(")")?;
                // torch.floor(-2.5) is not a floor of torch, and torch.log(x) is not one to the base x
                let long = matches!(&left, Expr::Sym(s) if s.chars().count() > 1);
                ensure!(
                    rest.len() == more_inputs(head) && !(long && head == "log_base"),
                    "Cannot read .{w}(...) here. Leave out a module in front of it, or put every input inside the brackets"
                );
                let mut args = vec![left];
                args.extend(rest);
                left = code_call(head, args)?;
                continue;
            }
            if mark == "[" && tight {
                self.next();
                if self.at("[") && self.spots[self.i].tight {
                    self.next();
                    let mut args = vec![left];
                    args.extend(self.items("]")?);
                    self.expect("]")?;
                    left = raw("Part", args);
                } else {
                    let args = self.items("]")?;
                    left = match left {
                        Expr::Sym(s) => apply(&s, args),
                        Expr::Call(h, mut inner) if &*h == "Derivative" && inner.len() < 3 => {
                            inner.extend(args);
                            Expr::Call(h, inner)
                        }
                        other => {
                            let mut all = vec![other];
                            all.extend(args);
                            raw("Invoke", all)
                        }
                    };
                }
                continue;
            }
            // (a > 0) & (b > 0) as SymPy prints it. In Wolfram nothing follows the & of a function
            let joins = mark == "&" && starts(&self.spots[self.i + 1].token);
            let (level, right) = match mark {
                ";" => (1, 2),
                "=" | ":=" => (4, 4),
                "//" => (7, 8),
                "&" if joins => (29, 30),
                "&" => (9, 9),
                "/." | "//." => (11, 12),
                "->" | ":>" => (12, 12),
                "/;" => (13, 14),
                "?" | "if" => (15, 15),
                "||" => (21, 22),
                "&&" => (22, 23),
                "∈" | "≈" => (25, 26),
                "∣" => (13, 14),
                "==" | "!=" | "<" | "<=" | ">" | ">=" | "===" | "=!=" => (27, 28),
                // C reads a > b & c > d as two claims, and Python and Rust start with b & c. So does this,
                // which puts a number next to the & and ends in a refusal
                "|" => (28, 29),
                "+" | "-" => (31, 32),
                "*" | "/" | "" | "(" | "{" | "#" => (40, 41),
                "." => (49, 50),
                "^" => (59, 58),
                "/@" | "@@" => (62, 62),
                "@" => (64, 64),
                "!" => (61, 0),
                "'" => (67, 0),
                _ => return Ok(left),
            };
            if level < need {
                return Ok(left);
            }
            if !matches!(mark, "" | "(" | "{" | "#") {
                self.next();
            }
            left = match mark {
                ";" => {
                    // A closing ; hides the result inside a formula. At the very end there would be nothing left to show
                    if matches!(self.peek(), End) {
                        return Ok(left);
                    }
                    let next = if self.at(")") || self.at("]") {
                        sym("Null")
                    } else {
                        self.expr(right)?
                    };
                    let mut parts = if left.is("CompoundExpression") {
                        left.args().to_vec()
                    } else {
                        vec![left]
                    };
                    if parts.last().is_some_and(|p| p.is_sym("Null")) && parts.len() > 1 {
                        parts.pop();
                    }
                    parts.push(next);
                    raw("CompoundExpression", parts)
                }
                "=" => raw("Set", vec![left, self.expr(right)?]),
                ":=" => raw("SetDelayed", vec![left, self.expr(right)?]),
                "//" => {
                    let f = self.expr(right)?;
                    let known = match &f {
                        Expr::Sym(s) => {
                            s.starts_with(char::is_uppercase)
                                || self.functions.contains(&**s)
                                || self.set.contains(&**s)
                                || look_up(&NAMES, s).is_some()
                        }
                        f => f.num().is_none() && !matches!(f.head(), "Plus" | "Times" | "Power"),
                    };
                    ensure!(
                        known,
                        "// uses a function here, as in x // N. Leave comments out, and write Floor[a/b] for Python's a // b"
                    );
                    match f {
                        Expr::Sym(s) => apply(&s, vec![left]),
                        f => raw("Invoke", vec![f, left]),
                    }
                }
                "&" if joins => {
                    let next = self.expr(right)?;
                    ensure!(
                        true_or_false(&left) && true_or_false(&next),
                        "& between numbers works on bits. Write BitAnd[a, b] for that, or && between two claims"
                    );
                    either("And", left, next)
                }
                "|" => {
                    let next = self.expr(right)?;
                    let claims = true_or_false(&left) && true_or_false(&next);
                    either(if claims { "Or" } else { "Alternatives" }, left, next)
                }
                "&" => raw("Function", vec![left]),
                "/." => raw("ReplaceAll", vec![left, self.expr(right)?]),
                "//." => raw("ReplaceRepeated", vec![left, self.expr(right)?]),
                "->" | ":>" => raw("Rule", vec![left, self.expr(right)?]),
                "/;" => raw("Condition", vec![left, self.expr(right)?]),
                "?" => {
                    let yes = self.expr(right)?;
                    self.expect(":")?;
                    let no = self.expr(right)?;
                    raw("Piecewise", vec![list(vec![list(vec![yes, left])]), no])
                }
                // Python writes yes if test else no
                "if" => {
                    let test = self.expr(right + 1)?;
                    self.expect("else")?;
                    let no = self.expr(right)?;
                    raw("Piecewise", vec![list(vec![list(vec![left, test])]), no])
                }
                "||" | "&&" => {
                    let head = if mark == "||" { "Or" } else { "And" };
                    either(head, left, self.expr(right)?)
                }
                "∈" => raw("Element", vec![left, self.expr(right)?]),
                "≈" => raw("Distributed", vec![left, self.expr(right)?]),
                "∣" => raw("Conditioned", vec![left, self.expr(right)?]),
                "===" => raw("SameQ", vec![left, self.expr(right)?]),
                "=!=" => raw("UnsameQ", vec![left, self.expr(right)?]),
                "==" | "!=" | "<" | "<=" | ">" | ">=" => {
                    // a < b <= c means both
                    let mut parts = vec![];
                    let mut mark = mark;
                    loop {
                        let next = self.expr(right)?;
                        parts.push(compare(mark, left, next.clone()));
                        left = next;
                        match self.peek() {
                            Mark(m @ ("==" | "!=" | "<" | "<=" | ">" | ">=")) => {
                                mark = m;
                                self.next();
                            }
                            _ => break,
                        }
                    }
                    if parts.len() == 1 {
                        parts.pop().unwrap()
                    } else {
                        raw("And", parts)
                    }
                }
                "+" => raw("Plus", vec![left, self.expr(right)?]),
                "-" => raw(
                    "Plus",
                    vec![left, raw("Times", vec![int(-1), self.expr(right)?])],
                ),
                "*" | "" | "(" | "{" | "#" => raw("Times", vec![left, self.expr(right)?]),
                "/" => raw(
                    "Times",
                    vec![left, raw("Power", vec![self.expr(right)?, int(-1)])],
                ),
                "." => raw("Dot", vec![left, self.expr(right)?]),
                "^" => raw("Power", vec![left, self.expr(right)?]),
                "/@" => raw("Map", vec![left, self.expr(right)?]),
                "@@" => raw("Apply", vec![left, self.expr(right)?]),
                "@" => match (left, self.expr(right)?) {
                    (Expr::Sym(s), arg) => apply(&s, vec![arg]),
                    (f, arg) => raw("Invoke", vec![f, arg]),
                },
                "!" => raw("Factorial", vec![left]),
                _ => match left {
                    Expr::Call(h, args) if &*h == "Derivative" && args.len() == 2 => raw(
                        "Derivative",
                        vec![call("Plus", vec![args[0].clone(), int(1)]), args[1].clone()],
                    ),
                    f => raw("Derivative", vec![int(1), f]),
                },
            };
        }
    }
}

pub fn compare(mark: &str, a: Expr, b: Expr) -> Expr {
    match mark {
        "<" => raw("Less", vec![a, b]),
        "<=" => raw("LessEqual", vec![a, b]),
        ">" => raw("Less", vec![b, a]),
        ">=" => raw("LessEqual", vec![b, a]),
        "==" => raw("Equal", vec![a, b]),
        _ => raw("Unequal", vec![a, b]),
    }
}

fn apply(head: &str, mut args: Vec<Expr>) -> Expr {
    let chain = |mark: &str, args: Vec<Expr>| {
        let mut parts = vec![];
        for pair in args.windows(2) {
            parts.push(compare(mark, pair[0].clone(), pair[1].clone()));
        }
        if parts.len() == 1 {
            parts.pop().unwrap()
        } else {
            raw("And", parts)
        }
    };
    match head {
        // Python's atan2 takes y first
        "atan2" if args.len() == 2 => {
            args.swap(0, 1);
            raw("ArcTan", args)
        }
        "Greater" | "Gt" => chain(">", args),
        "GreaterEqual" | "Ge" => chain(">=", args),
        "Less" | "Lt" => chain("<", args),
        "LessEqual" | "Le" => chain("<=", args),
        "Equal" | "Eq" => chain("==", args),
        "Unequal" | "Ne" => chain("!=", args),
        "Subtract" if args.len() == 2 => {
            let b = args.pop().unwrap();
            raw(
                "Plus",
                vec![args.pop().unwrap(), raw("Times", vec![int(-1), b])],
            )
        }
        "Divide" if args.len() == 2 => {
            let b = args.pop().unwrap();
            raw(
                "Times",
                vec![args.pop().unwrap(), raw("Power", vec![b, int(-1)])],
            )
        }
        "Piecewise" if !args.is_empty() && args.iter().all(|a| a.is("Pair")) => raw(
            "Piecewise",
            vec![list(args.iter().map(|a| list(a.args().to_vec())).collect())],
        ),
        _ => Expr::Call(Name::from(head), args),
    }
}

// Constants as C, Rust, Python and JavaScript name them
fn constant(name: &str) -> Option<Expr> {
    let root = |n: i64, k: Expr| raw("Power", vec![int(n), k]);
    let log = |n: i64| raw("Log", vec![int(n)]);
    let pi = |a: i64, b: i64| raw("Times", vec![ratio(a, b), sym("Pi")]);
    let over = |a: Expr, b: Expr| raw("Times", vec![a, raw("Power", vec![b, int(-1)])]);
    Some(match name.strip_prefix("M_").unwrap_or(name) {
        "pi" | "PI" | "Pi" => sym("Pi"),
        "TAU" => pi(2, 1),
        "FRAC_PI_2" | "PI_2" => pi(1, 2),
        "FRAC_PI_3" => pi(1, 3),
        "FRAC_PI_4" | "PI_4" => pi(1, 4),
        "FRAC_PI_6" => pi(1, 6),
        "FRAC_PI_8" => pi(1, 8),
        "FRAC_1_PI" | "1_PI" => over(int(1), sym("Pi")),
        "FRAC_2_PI" | "2_PI" => over(int(2), sym("Pi")),
        "FRAC_2_SQRT_PI" | "2_SQRTPI" => over(int(2), raw("Sqrt", vec![sym("Pi")])),
        "SQRT_2" | "SQRT2" => root(2, ratio(1, 2)),
        "FRAC_1_SQRT_2" | "SQRT1_2" => root(2, ratio(-1, 2)),
        "LN_2" | "LN2" => log(2),
        "LN_10" | "LN10" => log(10),
        "LOG2_E" | "LOG2E" => over(int(1), log(2)),
        "LOG10_E" | "LOG10E" => over(int(1), log(10)),
        "E" => sym("E"),
        "oo" | "Infinity" => sym("Infinity"),
        _ => return None,
    })
}

// What a Rust method means. Some of them differ from the function of the same name
fn method(name: &str) -> Option<&'static str> {
    match name {
        "round" => Some("round_away"),
        "fract" => Some("fract_trunc"),
        "ln" => Some("ln"),
        "log" => Some("log_base"),
        _ => look_up(&NAMES, name).or_else(|| look_up(&CALLS, name)),
    }
}

// What a method takes besides the value in front of the dot
fn more_inputs(head: &str) -> usize {
    match head {
        "Max" | "Min" | "Mod" | "GCD" | "LCM" | "Binomial" | "Collect" | "Apart" | "pow"
        | "hypot" | "fmod" | "step" | "atan2" | "log_base" => 1,
        "clamp" | "mix" | "smoothstep" | "mul_add" | "where" => 2,
        _ => 0,
    }
}

// Functions from code, written out in Wolfram's own
fn code_call(head: &str, args: Vec<Expr>) -> Result<Expr> {
    let need = match head {
        "pow" | "hypot" | "fmod" | "Mod" | "step" | "atan2" | "log_base" => 2,
        "clamp" | "mix" | "smoothstep" | "mul_add" | "where" => 3,
        "log1p" | "expm1" | "exp2" | "exp10" | "cbrt" | "trunc" | "fract" | "saturate"
        | "square" | "recip" | "to_radians" | "to_degrees" | "round_away" | "fract_trunc"
        | "ln" | "same" => 1,
        _ => return Ok(apply(head, args)),
    };
    ensure!(
        args.len() == need,
        "{head} needs {need} inputs, not {}",
        args.len()
    );
    let a = args[0].clone();
    let get = |i: usize| args[i].clone();
    let plus = |p: Expr, q: Expr| raw("Plus", vec![p, q]);
    let times = |p: Expr, q: Expr| raw("Times", vec![p, q]);
    let minus = |p: Expr, q: Expr| plus(p, times(int(-1), q));
    let pow = |p: Expr, q: Expr| raw("Power", vec![p, q]);
    let one = |h: &str, p: Expr| raw(h, vec![p]);
    // Towards zero, as code does it
    let cut = |p: Expr| times(one("Sign", p.clone()), one("Floor", one("Abs", p)));
    let within = |p: Expr, lo: Expr, hi: Expr| raw("Max", vec![lo, raw("Min", vec![hi, p])]);
    Ok(match head {
        "pow" => pow(a, get(1)),
        "hypot" => one("Sqrt", plus(pow(a, int(2)), pow(get(1), int(2)))),
        "fmod" => minus(
            a.clone(),
            times(get(1), cut(times(a, pow(get(1), int(-1))))),
        ),
        "step" => one("UnitStep", minus(get(1), a)),
        "log_base" => times(one("Log", a), pow(one("Log", get(1)), int(-1))),
        "ln" => one("Log", a),
        "same" => a,
        "clamp" => raw("Clip", vec![a, list(vec![get(1), get(2)])]),
        "saturate" => within(a, int(0), int(1)),
        "mix" => plus(a.clone(), times(minus(get(1), a), get(2))),
        "smoothstep" => {
            let t = within(
                times(minus(get(2), a.clone()), pow(minus(get(1), a), int(-1))),
                int(0),
                int(1),
            );
            times(pow(t.clone(), int(2)), minus(int(3), times(int(2), t)))
        }
        "mul_add" => plus(times(a, get(1)), get(2)),
        "where" => raw("Piecewise", vec![list(vec![list(vec![get(1), a])]), get(2)]),
        "square" => pow(a, int(2)),
        "log1p" => one("Log", plus(int(1), a)),
        "expm1" => minus(one("Exp", a), int(1)),
        "exp2" => pow(int(2), a),
        "exp10" => pow(int(10), a),
        "cbrt" => times(one("Sign", a.clone()), pow(one("Abs", a), ratio(1, 3))),
        "trunc" => cut(a),
        "fract" => minus(a.clone(), one("Floor", a)),
        "fract_trunc" => minus(a.clone(), cut(a)),
        "round_away" => times(
            one("Sign", a.clone()),
            one("Floor", plus(one("Abs", a), ratio(1, 2))),
        ),
        "recip" => pow(a, int(-1)),
        "to_radians" => times(a, times(ratio(1, 180), sym("Pi"))),
        "to_degrees" => times(a, times(int(180), pow(sym("Pi"), int(-1)))),
        _ => apply(head, args.clone()),
    })
}
