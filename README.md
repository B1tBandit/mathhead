# Math Head

Give this to your AI agent so it doesn't have to do math in its head. If you ask how long it takes to fall 50 meters, your agent runs this:

```sh
mathhead 'N[Solve[50 == 9.81 t^2/2 && t > 0, t]]'
```

```text
{{t -> 3.1927542840705046}}
Solve: every solution was put back into the equations. Only real ones are listed.
```

So the fall takes about 3.2 seconds, and the second line says how the answer was checked.

Math Head is a command-line program written in Rust. It runs on your own computer, so you don't need an account, and it never goes online.

<!-- Safari slows down on the AVIF and the WebP. Only Safari accepts HEIC, so that type gives it the GIF. -->
<picture>
  <source type="image/heic-sequence" srcset="assets/one-hour.gif">
  <source type="image/avif" srcset="assets/one-hour.avif">
  <img src="assets/one-hour.webp" width="720" alt="An AI agent with an old computer monitor for a head does math in a diner. It finds x != 1.">
</picture>

*My agent said this would take an hour and 3,000 lines of code. It took two days and 27,000.*

## What you can ask

| You want | Ask | You get |
| --- | --- | --- |
| x, when 3x + 7 is 22 | `Solve[3x + 7 == 22, x]` | `{{x -> 5}}` |
| Two numbers that add up to 10 and are 4 apart | `Solve[{x + y == 10, x - y == 4}, {x, y}]` | `{{x -> 7, y -> 3}}` |
| What $1,000 grows to in 10 years at 5% a year, added monthly | `N[1000 (1 + 0.05/12)^120]` | `1647.009497690283` |
| The best price p, if you sell 100 - 2p of them | `Maximize[{p (100 - 2p), 0 <= p <= 50}, p]` | `{1250, {p -> 25}}` |
| The odds of 15 or more on 4d6, dropping the lowest | `Chance[4d6kh3 >= 15]` | `25/108` |
| The average damage of 1d8 + 3, if you hit when 1d20 + 5 gets to 15 | `Average[If[1d20 + 5 >= 15, 1d8 + 3, 0]]` | `33/8` |
| 60 miles per hour in km/h | `UnitConvert[Quantity[60.0, "mi/h"], "km/h"]` | `Quantity[96.56064, "km/h"]` |
| A derivative | `D[x^2 Sin[x], x]` | `x*(2*Sin[x] + x*Cos[x])` |
| An integral | `Integrate[x^2, {x, 0, 3}]` | `9` |
| 1 + 1/4 + 1/9 and so on, forever | `Sum[1/k^2, {k, 1, Infinity}]` | `Pi^2/6` |
| The answer to a line of Python | `math.sqrt(3**2 + 4**2)` | `5` |
| A formula as Rust code | `Rust["drop", 9.81 t^2/2, {t, 0, 10}]` | The function, and a test with 24 right answers in it |

Answers are exact, so `1/3 + 1/6` gives `1/2`. If you want a decimal, put `N[...]` around the question, like the example at the top.

You write questions in the common part of the Wolfram Language, but Math Head also reads most formulas from Python, JavaScript, C, shaders and Rust. If it can't read one, it says so.

Run `mathhead --help` for more examples. If your shell has trouble with the quotes, put the question in a file and run `mathhead --file question.txt`.

## Give it to your agent

You'll need [Git](https://git-scm.com/downloads) and a 64-bit version of [Rust](https://rustup.rs) 1.89 or newer. On Windows, use PowerShell 7.3 or newer so the quotes in the examples work.

```sh
git clone https://github.com/B1tBandit/mathhead
cd mathhead
cargo install --path . --locked
```

Run `mathhead '1/3 + 1/6'` and check that it prints `1/2`.

Then copy the skill, which tells your agent when to use Math Head and how to ask. The commands below use `~/.claude/skills` for Claude Code, so replace it with `~/.agents/skills` for Codex.

On macOS or Linux, run these commands in the same folder.

```sh
mkdir -p ~/.claude/skills
cp -r skills/derive-and-check ~/.claude/skills
```

On Windows, run these in PowerShell.

```powershell
New-Item -ItemType Directory -Force -Path ~/.claude/skills | Out-Null
Copy-Item -Recurse -Force -LiteralPath ./skills/derive-and-check -Destination ~/.claude/skills
```

Open a new session so your agent sees the skill.

Any other agent that can run commands can use Math Head too, if you tell it to run `mathhead --help` first.

## Use it without an agent

You can also use Math Head as a calculator by typing the questions yourself, or build an app around it. It's only a command for now, so a PC app can run it, but a phone app would need a library version first.

The first line it prints is the answer, and any lines after that are notes, such as how the answer was checked. `Rust[...]` prints a whole file instead. If Math Head can't answer, the exit code is 1.

## Check a formula you already have

A shorter formula isn't always the same formula. `(x^2-1)/(x-1)` looks like it's just `x+1`, so ask:

```sh
mathhead 'FullSimplify[(x^2-1)/(x-1) == x+1]'
```

```text
x != 1
Simplify: Proven: both sides are the same.
Simplify: it holds wherever every part has a value, and the answer says where that is.
```

They're the same unless x is 1, where the first one divides by zero. That's the `x != 1` in the picture.

You can also ask if something is always true, like whether sin(x) is less than x for every x from 0 to 1:

```sh
mathhead 'Resolve[ForAll[x, 0 <= x <= 1, Sin[x] < x], Reals]'
```

```text
False
ForAll: Proven false. It fails at x = 0.
```

## What it can't do

- It only uses real numbers, so `Solve[x^2 + 1 == 0, x]` gives `{}`.
- It can't prove that something is true for every whole number. Ask about every real number instead, because if that's `True`, it's true for the whole ones too.
- It does exact math and your code rounds, so a formula can be right here and still lose digits in `f32` or `f64`. The test from `Rust[...]` checks for that.
- It gives up after 45 seconds unless you allow more time with `--seconds 60`. One question can use up to 4 GiB of memory.

The [engines page](skills/derive-and-check/references/engines.md) shows what to use for the rest, such as SymPy for complex numbers.

## If you get a wrong answer

Open an issue with the question you asked.

To fix it yourself, add the question and the right answer to [src/cases.txt](src/cases.txt). Run `cargo test --release` and watch it fail, then fix the engine. There are about 1,900 questions in that file, and all of them have to pass.

## License

[MIT](LICENSE). Math Head isn't affiliated with Wolfram Research.
