# Engines

How to call each one and where it misleads.

## Math Head

```sh
mathhead <<'EOF'
x = x0 + v0*t - 9.81/2*t^2
Solve[D[x, t] == 0, t]
EOF
```

Put each step on a line of its own. A name you set stays for the lines after it, and the last line is the answer. `mathhead --help` lists the common questions.

**Input**

- It reads the common part of Wolfram's language. Wolfram's own names start with a capital letter and use square brackets.
- It also reads formulas as SymPy, Python, JavaScript, C, shaders and Rust write them, such as `math.sqrt(x)`, `np.where(x > 0, x, 0)`, `x if x > 0 and y > 0 else 0`, `sqrtf(x)`, `(double)x`, `x.powi(2)` and a line that starts with `let` or `float`.
- A call it does not know, such as `sigmoid(x)`, is refused. Write it out as `1/(1 + exp(-x))`. One letter in front of a bracket multiplies, so `f(0)` is 0.
- `^` is always a power. `7/2` is 3.5, even if the language you copied from cuts it to 3.
- Most everyday names work, such as `Eigensystem`, `RotationMatrix`, `Fit`, `Apart`, `Quantile`, `PowerMod` and `BitAnd`. One that does not work says so.
- `%` and `round(x)` are refused, because languages disagree on them. Write `Mod[x, n]` for the remainder in Python, `fmod(x, n)` for C and Rust, and `Round[x]` for ties to even.
- `fract(x)` is the shader version and `x.fract()` is the Rust version. They differ below 0.
- `&` and `|` join claims in brackets, as in `(x > 0) & (x < 1)`. For the bits of a number write `BitAnd[6, 3]`, `BitOr[6, 1]` or `BitNot[5]`.
- A number is never true or false, and true is not 1. Write `x != 0`, and `Boole[x > 0]` for 1 or 0.
- Every die you write is one roll, so `2d6 + 2d6` is two rolls. Name a roll to use it twice, as in `r = 1d20; Average[If[r == 20, 2d8, 1d8]]`.
- Leave comments out of code you paste. `#` and `//` already mean something here.
- Decimals are exact, so `0.1` is 1/10. Angles are in radians.

**Answers**

- Every letter is a real number, so `Sqrt[x^2]` is `Abs[x]`. Say what else you know, as in `Simplify[Sqrt[x^2], x > 0]` or `Assumptions -> a > 0`.
- Check the assumptions, any conditions in the answer and the notes below it. For example, `FullSimplify[x/x == 1]` gives `x != 0`.
- If the equation comes back unchanged, look for a counterexample in the notes. Matching digits alone leave the question open.
- `Simplify[x/x]` gives `1` and a note that the input has no value at 0. Inside `Resolve` and the other solvers that gap still counts, so `Resolve[ForAll[x, x/x == 1], Reals]` is `False`.
- An answer with letters may hold for only part of their range. A line below it says so. Wrap the question in `Assuming[a > 0, ...]` to get the form you need. Single exceptions, such as `a == 0` in `1/a`, are not always named.
- It proves the math, not the rounding in `f32` or `f64`. A claim that only just holds can still break in code.
- `Solve` and `Reduce` list real answers only. A power of a number below 0 only has a value where the power is whole. For a cube root write `CubeRoot[x]`.
- A wave such as `Sin[x]` needs plain limits in `Reduce` and `Solve`, such as `0 <= x <= 10`.
- If a sum or an integral has no exact answer here, try `N[...]` for a numerical approximation.
- Split large questions to stay within the limits of 100,000 input tokens and 4 GiB of Rust heap space.

**Into code**

- `Rust["spring", {f, g}, {t, 0, 10}, {w, 1/10, 20}, "f32"]` writes a function that returns an array. It can reuse calculations shared across outputs. Leave out `"f32"` for 64-bit.
- It looks for undefined values and overflow in the function and its branch conditions. If it finds a problem, it refuses the range. Give that spot its own value, as in `Piecewise[{{1, x == 0}}, Sin[x]/x]`, or change the range.
- Read the comments above the function for the ranges and any warnings about sampling. The warnings list up to two example locations. Test near poles and branch boundaries yourself.
- Run the test to check the generated code against the reference values at the listed points. Rounding can change a branch decision even when every value fits.
- For a formula with at least one input range, `Samples` takes the same arguments without the name. It gives at least 24 rows of `{{inputs}, {outputs}}`, with the outputs in 64-bit. With `"f32"` the inputs are rounded to 32-bit first.

**Not covered**

It says so and stops. Ask another way first.

| It refuses | Ask this |
| --- | --- |
| A claim about every whole number | The same claim about every real number, such as `Resolve[ForAll[n, n >= 1, n^2 >= n], Reals]`. `True` covers the whole ones too. `False` can mean it only fails between them, so look at the point it gives |
| Whether 6 always divides `n^3 - n` | One full round of remainders, `Table[Mod[n^3 - n, 6], {n, 0, 5}]`. With whole-number coefficients they repeat after that, so all zeros prove it |
| A power of a number below 0, such as `(-2)^k` | Even and odd `k` apart, as `4^m` and `-2*4^m` |
| Two independent random numbers, both continuous | The chance that the first is larger is `N[Integrate[PDF[NormalDistribution[1, 1], x] CDF[NormalDistribution[0, 2], x], {x, -Infinity, Infinity}]]`. The first one goes in `PDF` and the second in `CDF`. Leave `N` off to look for an exact answer. When both are normal their difference is too, so `Probability[d > 0, d \[Distributed] NormalDistribution[1 - 0, Sqrt[1^2 + 2^2]]]` gives the exact answer |
| A distribution it does not know | `Integrate` over its density |
| `FindFit` with a curve such as `a Exp[b x]` | `NMinimize` on the sum of the squared misses |
| `Reduce` with several letters | `Resolve` for the one claim you need, or `FindInstance` for a point |

Use the tools below for complex numbers, `NDSolve` and whatever is left. They need no install, only [uv](https://docs.astral.sh/uv/getting-started/installation/).

## Z3

For whole numbers, bits and yes or no logic. Save the example below as `check.py`.

```sh
uv run --no-project --with "sympy==1.14.*" --with z3-solver python check.py
```

```python
from z3 import BitVecs, Solver, sat

low, high = BitVecs("low high", 32)
s = Solver()
s.set("timeout", 5000)
s.add(0 <= low, low <= high, (low + high) / 2 < 0)
result = s.check()
print(s.model() if result == sat else result)
```

- Give it the ranges and the opposite of the claim. `unsat` proves the claim. `unknown` proves nothing.
- `Int` never overflows and `Real` never rounds. Use `BitVec("n", 32)` to find overflow, as above. `Float64()` covers rounding in small formulas.
- `Int` division rounds down when the divisor is above 0, so -7 / 2 is -4. Rust gives -3.
- It has no sine or exponential, and it rarely settles a power with a letter in it. Use `mathhead` for those.
- It can answer `unknown` for a remainder such as `(n*n*n - n) % 6`. Use the round of remainders above.
- Put a counterexample back through the real formula before you believe it.

## SciPy

For a differential equation that `DSolve` cannot solve. Save this as `run.py`.

```sh
uv run --no-project --with scipy python run.py
```

```python
from math import sin
from scipy.integrate import solve_ivp

for tol in (1e-9, 1e-12):
    r = solve_ivp(lambda t, x: [-x[0]**3 + sin(t)], (0, 10), [1.0], method="DOP853", rtol=tol, atol=tol)
    print(r.status, r.y[0][-1])
```

- Always set `method`, `rtol` and `atol`. Without them this example reports success and gives 0.4331. The answer is 0.4322.
- Trust only the digits that both runs share.
- Status 0 means it reached the end. With -1 it stopped early, often because a value grows without limit there.
- If it crawls, use `method="Radau"`.
- It gives numbers for one set of inputs and proves nothing about the others.

## SymPy

For complex numbers and whatever is left. Run it with the same command as Z3. Give up after 20 seconds.

- Declare every symbol `real` or `positive`, unless it can be complex. For real `x`, `sqrt(x**2)` is `Abs(x)`. For positive `x` it is `x`. For real `x`, `solve(x**2 + 1)` finds nothing. `nroots` gives every root of a polynomial in decimals.
- For a large number that `FactorInteger` cannot split, use `factorint`.
- `subs` swaps one symbol at a time, so a value you just put in can be swapped again. Pass `simultaneous=True` when one result feeds the next.
- Check generated code against the original formula. For supported expressions, paste the SymPy result into `Rust[...]` in `mathhead` and run the test it writes.
- Never clean up a number with `nsimplify`. It turns `1.000000001` into 1.
- It can fail to see that two forms are equal. Ask `mathhead` with `FullSimplify[a == b]`.

## Finite differences

- In 64-bit, start with steps around `1e-6 * max(1, abs(x))`. Large steps can miss the curve and small ones can lose digits. Look for agreement across several steps before comparing with the 32-bit code.
- At the corner of a `max`, `abs` or clamp, a central difference gives the average of both sides. Test each side alone.

## Rust against math

- `0.0_f64.signum()` is 1. The sign of 0 is 0.
- `-u` is -0.0 when `u` is 0, and `(-0.0_f64).atan2(-1.0)` is -Pi, not Pi. Write `(-u + 0.0).atan2(-1.0)`, as `Rust[...]` does.
- `%` keeps the sign of the left number. Use `rem_euclid` to wrap an angle.
- `powf(1.0 / 3.0)` gives NaN below 0. `cbrt` gives the real root.
