// Rows and columns read best by number
#![allow(clippy::needless_range_loop)]

mod algebra;
mod bounds;
mod calculus;
mod chance;
mod clash;
mod corners;
mod distribution;
mod equal;
mod eval;
mod expr;
mod fraction;
mod gaps;
mod integrate;
mod limits;
mod matrix;
mod minimize;
mod name;
mod parse;
mod pieces;
mod poly;
mod quantifier;
mod range;
mod real;
mod reduce;
mod root;
mod rust;
mod search;
mod simplify;
mod solve;
mod sum;
#[cfg(test)]
mod tests;
mod turns;
mod units;
mod walk;
mod whole;

use anyhow::{Context, Result, anyhow, bail, ensure};
use std::{
    env, fs,
    io::{IsTerminal, Read, stdin},
    panic,
    process::exit,
    sync::mpsc,
    thread,
    time::Duration,
};

const HELP: &str = "mathhead [--seconds N] '<text>'
mathhead [--seconds N] --file FILE
mathhead [--seconds N] < FILE
mathhead --version

Works out math on this computer. Ask in the common part of Wolfram's language, or paste a formula from SymPy,
Python, JavaScript, C, a shader or Rust. Put each step on its own line, or a semicolon between them.

Check the exit code first. Exit code 1 means there is no answer, whatever was printed. Read the notes after
the answer. A question that comes back unchanged is still open. Matching digits alone do not prove equality.
Rust writes a whole file. Read its range comments and run the generated test before using the code.

Answers are exact, so 1/3 + 1/6 gives 1/2. N[...] gives a decimal. Letters are real and decimals are exact.
A claim fails where a part has no value, such as 1/x at 0. FullSimplify[x/x == 1] gives x != 0, which is where
it holds.

  Solve[x^2 - 5x + 6 == 0, x]                         every x that fits. Solve[{a, b}, {x, y}] for two letters
  N[1000 (1 + 0.05/12)^120]                           a plain number. math.sqrt(2) and np.pi work too
  D[x^2 Sin[x], x]                                    slope. D[f, {{x, y, z}}] gives all of them
  Integrate[Log[1+x]/(1+x^2), {x, 0, 1}]              also Sum, Limit, Series, DSolve, RSolve
  Minimize[{x^2 + y^2, x + y >= 1}, {x, y}]           lowest value and where. NMinimize gives decimals
  UnitConvert[Quantity[60, \"mi/h\"], \"m/s\"]            refuses units that do not match
  Chance[4d6kh3 >= 15]                                exact dice odds. Average[2d20kh1 + 5] too
  r = 1d20; Average[If[r == 20, 2d8, 1d8]]            a name keeps the same roll
  Probability[x > 1, x \\[Distributed] NormalDistribution[0, 1]]    also Expectation, CDF, Quantile
  FullSimplify[Sin[x]^2 == (1-Cos[2x])/2]             are two forms the same?
  Resolve[ForAll[x, 0<=x<=1, Sin[x] <= x], Reals]     proof, or a point that breaks it
  FindInstance[x + y > 3 && x < 1, {x, y}, Reals]     a point that fits, or proof that none does
  Reduce[ForAll[x, x^2 + a x + 1 > 0], a, Reals]      which a always work
  Rust[\"drop\", 9.81 t^2/2, {t, 0, 10}]                a Rust function and its test. Add \"f32\" for 32-bit
  Samples[Exp[-x], {x, 0, 5}]                         inputs with their answers, to test any language

--seconds sets the search time from 0.1 to 3600 seconds. The default is 10. After reading the input,
the command waits up to 3 times that plus 15 seconds for an answer.
The scanner allows up to 100,000 tokens. The Rust heap budget is 4 GiB.
";

fn main() {
    if let Err(error) = run(env::args().skip(1).collect()) {
        eprintln!("mathhead: {error:#}");
        exit(1);
    }
}

fn run(args: Vec<String>) -> Result<()> {
    let mut seconds = 10.0;
    let (mut text, mut file) = (None, None);
    let mut args = args.into_iter();
    while let Some(a) = args.next() {
        match a.as_str() {
            "--help" | "-h" => {
                print!("{HELP}");
                return Ok(());
            }
            "--version" | "-V" => {
                println!("mathhead {}", env!("CARGO_PKG_VERSION"));
                return Ok(());
            }
            "--seconds" => {
                let given = args.next().and_then(|a| a.parse().ok());
                seconds = given.unwrap_or(0.0);
                ensure!(
                    (0.1..=3600.0).contains(&seconds),
                    "--seconds needs a number from 0.1 to 3600"
                );
            }
            "--file" => {
                ensure!(
                    text.is_none() && file.is_none(),
                    "Give one question, either as text or with --file"
                );
                file = Some(args.next().context("--file needs a path")?);
            }
            // Two minus signs are valid math, so a typo would come back as an answer
            _ if a.starts_with("--") => bail!("Unknown option {a}. Run mathhead --help"),
            _ if text.is_none() && file.is_none() => text = Some(a),
            _ => bail!("Put the whole question in one pair of quotes"),
        }
    }
    // Input without an end stops at the limit too
    limits::limit_memory();
    let text = match (text, file) {
        (Some(t), _) => t,
        (_, Some(f)) => fs::read_to_string(f)?,
        // Nobody typed a question, so don't sit there waiting for one
        _ if stdin().is_terminal() => {
            print!("{HELP}");
            return Ok(());
        }
        _ => {
            let mut t = String::new();
            stdin().read_to_string(&mut t)?;
            t
        }
    };
    ensure!(
        !text.trim().is_empty(),
        "Nothing to work out. Run mathhead --help"
    );
    // A crash turns into a plain error below. Rust's own report only shows when asked for
    if env::var_os("RUST_BACKTRACE").is_none() {
        panic::set_hook(Box::new(|_| {}));
    }
    let out = work_out(text, seconds)?;
    println!("{}", out.text);
    for n in &out.notes {
        println!("{n}");
    }
    ensure!(out.trouble.is_empty(), "{}", out.trouble.join("\n"));
    Ok(())
}

// Long formulas nest deeply, and a hard one must not run forever
fn work_out(text: String, seconds: f64) -> Result<Answer> {
    let (send, wait) = mpsc::channel();
    thread::Builder::new()
        .stack_size(limits::STACK)
        .spawn(move || send.send(answer(&text, seconds)))?;
    let limit = Duration::from_secs_f64(seconds * 3.0 + 15.0);
    wait.recv_timeout(limit).map_err(|e| match e {
        mpsc::RecvTimeoutError::Timeout => anyhow!(
            "No answer in {} seconds. Shrink the range, or allow more with --seconds",
            limit.as_secs()
        ),
        _ => anyhow!("The math engine stopped on this one. Split it into smaller questions"),
    })?
}

struct Answer {
    text: String,
    notes: Vec<String>,
    trouble: Vec<String>,
}

fn answer(text: &str, seconds: f64) -> Result<Answer> {
    let mut m = eval::Machine::new(seconds, has_decimal(text));
    let question = parse::parse(text)?;
    chance::check(&question)?;
    let e = m.run(&question)?;
    ensure!(!chance::has_roll(&e), "{}", chance::ALONE);
    ensure!(!eval::counts_truth(&e), "{}", eval::NOT_A_NUMBER);
    let text = m.show(&e);
    // Rust code goes straight into a file, so there every line of a note has to be a comment
    if let expr::Expr::Str(_) = e {
        for n in &mut m.notes {
            *n = format!("// {}", n.replace('\n', "\n// "));
        }
    }
    Ok(Answer {
        text,
        notes: m.notes,
        trouble: m.trouble,
    })
}

// Decimals in the question ask for decimals in the answer
fn has_decimal(text: &str) -> bool {
    let c: Vec<char> = text.chars().collect();
    c.windows(2)
        .enumerate()
        .any(|(i, w)| w[0] == '.' && w[1].is_ascii_digit() && (i == 0 || !c[i - 1].is_alphabetic()))
}
