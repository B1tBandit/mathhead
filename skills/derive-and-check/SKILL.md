---
name: derive-and-check
description: Always use this when doing math, in a question or in code.
license: MIT
---

# Derive and check

A wrong sign or a missed limit looks fine on paper and turns up hours into a run. Let an engine do the algebra, try to break the result in seconds, then build on it.

Size it to the work. If the user only wants an answer, such as the odds of a dice roll, ask the engine, then reply with the answer and how it was checked.

## 1. Write down the claim

- Every input with its unit and the range it can really take.
- What must always hold, such as "never points inward", "the chances add up to 1" or "same answer as the slow version".
- What each constant means. Adding numbers with different units, such as a gap in mm and a cosine, is a mistake until you can say what the constant between them converts.

## 2. Derive it with `mathhead`

Never do algebra, derivatives or unit conversions in your head. `mathhead` reads a subset of Wolfram text and many formulas pasted from code. Nothing leaves this computer, so private work is fine.

```sh
mathhead 'Resolve[ForAll[{x, y}, 0<=x<=1 && 0<=y<=2, x y <= x + y], Reals]'
```

| To | Ask |
| --- | --- |
| Solve for a letter | `Solve[x^2 - 5x + 6 == 0, x]` |
| Get a plain number | `N[1000 (1 + 0.05/12)^120]` |
| Add up, find an area or a limit | `Sum`, `Integrate`, `Limit` |
| Get a slope or a whole gradient | `D[f, x]` or `D[f, {{x, y, z}}]` |
| Check that two forms are the same | `FullSimplify[a == b, x > 0]` |
| Prove that something always holds | `Resolve[ForAll[{x, y}, limits, claim], Reals]` |
| Find a case that fits, or show there is none | `FindInstance[limits && case, {x, y}, Reals]` |
| Find which settings always work | `Reduce[ForAll[x, claim], a, Reals]` |
| Find the best value and where it is | `Minimize[{f, limits}, {x, y}]` or `Maximize`. `NMinimize` gives decimals |
| Solve a differential equation or a recurrence | `DSolve` or `RSolve` |
| Get exact dice odds | `Chance[4d6kh3 >= 15]` or `Average[If[1d20 + 5 >= 15, 1d8 + 3, 0]]` |
| Get a chance or an average | `Probability[x > 1, x \[Distributed] NormalDistribution[0, 1]]` or `Expectation` |
| Convert units | `UnitConvert[Quantity[60, "mi/h"], "m/s"]` |
| Write it as Rust with a test | `Rust["drop", 9.81 t^2/2, {t, 0, 10}]` |
| Get test values for any other language | `Samples[f, {x, 0, 1}]` |

- Check the exit code first. Exit code 1 means there is no answer yet, whatever was printed. "Not settled" proves nothing. Allow more time with `--seconds 60` or shrink the range.
- Read the notes after the answer. Each "Proven" line covers only the claim it names. A point can meet every condition even when the search has yet to prove it is the best. "Matches to 56 digits" is strong evidence and no more. A question that comes back unchanged is still open.
- Every letter is a real number. `Solve` leaves complex answers out, exits 0 and says so in a note.
- Give every letter its range. A claim also fails where a part has no value, such as `1/x` at 0. When two sides match everywhere else, the answer is the condition, so `FullSimplify[x/x == 1]` gives `x != 0`.
- Quotes inside the text can break the shell command. Put the text in a file and pass `--file`, or pipe it in.

When it says something is not covered, **read [engines](references/engines.md) first.** Many of those questions work when you ask another way, and it shows how. For the rest it shows how to call each tool below and where that tool gives a wrong answer without an error.

| For | Use |
| --- | --- |
| A claim about whole numbers, bits or overflow, or plain yes and no logic | Z3 |
| A differential equation with no exact answer | SciPy |
| Complex numbers, or anything else `mathhead` refuses | SymPy |
| Thousands of unknowns | The project's own compiled solver. Use an engine for its formula, never for its data |

All of them run on this computer. If none of them settles the claim, it is still open. Say so.

If `mathhead` is missing, install it with `cargo install --git https://github.com/B1tBandit/mathhead --locked`. It needs Rust.

## 3. Try to break it

Many claims need only one question to `mathhead`. Put the rest in a script that finishes in seconds, in a temp folder of its own. **No long run starts until all of it passes.**

- **Ask for a counterexample.** `Resolve[ForAll[...]]` answers `True` with a proof, or `False` with a point that breaks the claim. If it does not settle, the claim is open. A claim that only just touches its limit often settles with a small margin, such as `10^-6`. That proves it with the margin and no more, so report the margin.
- **Try the awkward inputs.** Zero, touching, parallel, flipped by 180 degrees, empty, one item, ties and the largest value.
- **Check gradients.** Compare the code with central differences in 64-bit, at a few steps around `1e-6 * max(1, abs(x))`. Look for a range of steps that agree. Choose a tolerance that fits the calculation and use an absolute limit near zero.
- **Check units and directions.** Run the formula once with a `Quantity` on every input that has a unit. Units that do not match are an error. Then push one known point through every transform and look for degrees against radians, rows against columns and left-handed against right-handed.
- **Check an algorithm.** Compare it with a slow, obvious version on thousands of small random inputs. Time it at n, 2n and 4n to confirm its cost. If it loops until done, name the number that must fall on every pass.

When it breaks, fix the formula and derive it again. Never patch the one input that failed.

## 4. Check the real code

A proof covers the formula. The code can still be wrong. `Rust[...]` writes the function and a test that holds it to answers worked out to 40 digits at points across the range. Read the range comments. Some checks cover only the sampled points. Add your own cases on both sides of every jump and at the nearest floating-point values to each boundary. A version you write by hand has to pass that same test. For another language, hold the code to the table from `Samples[...]`.

When the test misses by a few digits, the code loses precision there or was copied wrong. Rewrite it, such as `2 Sin[x/2]^2` for `1 - Cos[x]`. Loosen the test only if the product can live with the error.

Move results into code with a program, never by retyping. `Rust[...]` prints a whole file. Send it to a new temporary file, because a failed `>` leaves an empty one. Check the exit code, build it with `rustc --edition 2024 --test formula.rs` and run the test it makes. Only then replace a file in the project. If the project already has the function, keep it and move the written test over to it.

## 5. Keep it in the product

Put the formula, its valid range and its test in the project that uses it. A solver for one product belongs in that product's own library, never in a loose script. Turn the scratch script into the test or delete it. After a bug fix, run the new test on the old code once. It has to fail there.

## When a run goes wrong

Stop a run whose error count stalls or swings back and forth. Do not tune another constant. Take one failing case back to step 3. If you already tuned two, suspect the formula.

## Report

Lead with whether the claim holds. Then say how it was derived, what tried to break it and what is still unproven. If other formulas would hold too, say what your pick changes for the user. "Held on 10,000 random inputs" does not mean "proven".
