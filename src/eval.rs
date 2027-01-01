use super::{
    algebra,
    calculus::{diff, limit, one_turn, poly_in, series},
    chance, distribution,
    expr::{
        CONSTANTS, Call, Expr, Name, Num, Str, Sym, add, call, expand, gcd, int, is_claim, list,
        negate, pow, raw, sym, true_or_false, truth,
    },
    gaps::{attach, gaps, loses_domain, patchy},
    integrate,
    limits::STACK,
    matrix, minimize,
    name::{self, Known},
    parse,
    pieces::{Miss, check_miss, first_miss},
    quantifier::Settled,
    real::{Big, Point, Real, is_neg, is_zero, plain, settled, size},
    reduce, rust,
    simplify::{Facts, Verdict, is_zero_expr, settle_on, short, show_point, simplify, tidy},
    solve, sum, units, whole,
};
use anyhow::{Result, anyhow, bail, ensure};
use dashu::{base::UnsignedAbs, integer::UBig, rational::RBig};
use std::{cmp::Ordering, collections::HashMap, ptr::from_ref};

// Functions that act on each entry of a list
pub const EACH: [&str; 51] = [
    "Plus",
    "Times",
    "Power",
    "Sin",
    "Cos",
    "Tan",
    "Cot",
    "Sec",
    "Csc",
    "ArcSin",
    "ArcCos",
    "ArcTan",
    "Sinh",
    "Cosh",
    "Tanh",
    "Coth",
    "Sech",
    "Csch",
    "ArcSinh",
    "ArcCosh",
    "ArcTanh",
    "ArcCot",
    "ArcSec",
    "ArcCsc",
    "ArcCoth",
    "ArcSech",
    "ArcCsch",
    "IntegerPart",
    "FractionalPart",
    "Ramp",
    "Haversine",
    "Exp",
    "Log",
    "Log2",
    "Log10",
    "Sqrt",
    "CubeRoot",
    "Abs",
    "Sign",
    "Floor",
    "Ceiling",
    "Round",
    "Mod",
    "Erf",
    "Erfc",
    "Gamma",
    "Factorial",
    "Binomial",
    "Zeta",
    "UnitStep",
    "HeavisideTheta",
];

// Functions that take options such as Assumptions -> x > 0
const SOLVERS: [&str; 33] = [
    "Integrate",
    "NIntegrate",
    "Limit",
    "Series",
    "SeriesCoefficient",
    "Sum",
    "Simplify",
    "FullSimplify",
    "Refine",
    "Solve",
    "NSolve",
    "FindRoot",
    "DSolve",
    "DSolveValue",
    "RSolve",
    "RSolveValue",
    "Minimize",
    "Maximize",
    "MinValue",
    "MaxValue",
    "ArgMin",
    "ArgMax",
    "NMinimize",
    "NMaximize",
    "NMinValue",
    "NMaxValue",
    "NArgMin",
    "NArgMax",
    "LinearOptimization",
    "NLimit",
    "Reduce",
    "Resolve",
    "FindInstance",
];

// These only give another form of what they are given
const FORMS: [&str; 12] = [
    "Simplify",
    "FullSimplify",
    "Refine",
    "Together",
    "Cancel",
    "Expand",
    "ExpandAll",
    "Factor",
    "Apart",
    "Collect",
    "TrigExpand",
    "TrigReduce",
];

// These work with every part of what they are given, so each part needs a value
const USE_ALL: [&str; 47] = [
    "D",
    "Jacobian",
    "Hessian",
    "Grad",
    "Div",
    "Curl",
    "Laplacian",
    "Dot",
    "Cross",
    "Det",
    "Inverse",
    "Tr",
    "Norm",
    "Normalize",
    "Projection",
    "VectorAngle",
    "EuclideanDistance",
    "SquaredEuclideanDistance",
    "ManhattanDistance",
    "KroneckerProduct",
    "KroneckerDelta",
    "Outer",
    "LinearSolve",
    "LeastSquares",
    "MatrixPower",
    "MatrixExp",
    "Eigenvalues",
    "Eigenvectors",
    "Eigensystem",
    "CharacteristicPolynomial",
    "SingularValueList",
    "SymmetricMatrixQ",
    "OrthogonalMatrixQ",
    "PositiveDefiniteMatrixQ",
    "Total",
    "Mean",
    "Variance",
    "StandardDeviation",
    "RootMeanSquare",
    "Covariance",
    "Correlation",
    "Differences",
    "Quotient",
    "Rescale",
    "Beta",
    "Sinc",
    "PossibleZeroQ",
];

// These options change how Wolfram gets there, not what it works out
const PASSED: [&str; 11] = [
    "Method",
    "AccuracyGoal",
    "PrecisionGoal",
    "MaxIterations",
    "MaxRecursion",
    "GenerateConditions",
    "PerformanceGoal",
    "TimeConstraint",
    "MaxExtraConditions",
    "Cubics",
    "Quartics",
];

// How few and how many inputs each function takes
fn inputs(head: &str) -> Option<(usize, usize)> {
    const MANY: usize = usize::MAX;
    Some(match head {
        "List" | "And" | "Or" | "Alternatives" | "Plus" | "Times" | "Join" => (0, MANY),
        "Max" | "Min" | "Dot" | "Union" | "Invoke" | "GCD" | "LCM" | "PolynomialGCD"
        | "PolynomialLCM" | "BitAnd" | "BitOr" | "BitXor" | "KroneckerDelta" => (1, MANY),
        "Part" | "D" | "Integrate" | "Table" | "Sum" | "NSum" | "Product" | "Rust" | "Samples" => {
            (2, MANY)
        }
        "Log" | "ArcTan" | "Floor" | "Ceiling" | "Round" | "Norm" | "RotationMatrix" | "Sort"
        | "Flatten" | "Tuples" | "Subsets" | "Differences" | "Simplify" | "FullSimplify"
        | "Refine" | "Resolve" | "N" | "Rationalize" | "Clip" | "Piecewise" | "Quantity"
        | "QuantityMagnitude" | "Apart" | "EulerMatrix" | "RollPitchYawMatrix" | "FromDigits"
        | "BitShiftLeft" | "BitShiftRight" => (1, 2),
        "Range" | "Reduce" | "IntegerDigits" => (1, 3),
        "NormalDistribution" => (0, 2),
        "UniformDistribution" => (0, 1),
        "Power"
        | "Binomial"
        | "Beta"
        | "Distributed"
        | "Conditioned"
        | "Hessian"
        | "Jacobian"
        | "Less"
        | "LessEqual"
        | "Greater"
        | "GreaterEqual"
        | "Equal"
        | "Unequal"
        | "SameQ"
        | "UnsameQ"
        | "Implies"
        | "Element"
        | "Rule"
        | "ReplaceAll"
        | "ReplaceRepeated"
        | "Map"
        | "Apply"
        | "Select"
        | "SortBy"
        | "Take"
        | "Drop"
        | "Append"
        | "Prepend"
        | "ConstantArray"
        | "MapThread"
        | "Cross"
        | "LinearSolve"
        | "MatrixPower"
        | "Grad"
        | "Div"
        | "Curl"
        | "Laplacian"
        | "NIntegrate"
        | "Limit"
        | "Series"
        | "SeriesCoefficient"
        | "CoefficientList"
        | "FindRoot"
        | "Quotient"
        | "UnitConvert"
        | "FreeQ"
        | "Set"
        | "SetDelayed"
        | "Module"
        | "Block"
        | "With"
        | "Assuming"
        | "Count"
        | "Cases"
        | "MemberQ"
        | "NLimit"
        | "Collect"
        | "Exponent"
        | "Discriminant"
        | "InterpolatingPolynomial"
        | "FunctionDomain"
        | "ArcLength"
        | "CharacteristicPolynomial"
        | "LeastSquares"
        | "VectorAngle"
        | "Projection"
        | "KroneckerProduct"
        | "EuclideanDistance"
        | "SquaredEuclideanDistance"
        | "ManhattanDistance"
        | "ModularInverse"
        | "Divisible"
        | "Covariance"
        | "Correlation"
        | "PDF"
        | "CDF"
        | "SurvivalFunction"
        | "InverseCDF"
        | "Quantile"
        | "Probability"
        | "NProbability"
        | "Expectation"
        | "NExpectation"
        | "BinomialDistribution" => (2, 2),
        "Rescale" | "Mod" | "Partition" | "MinimalBy" | "MaximalBy" | "Fold" | "Coefficient"
        | "ForAll" | "Exists" | "Solve" | "NSolve" | "Minimize" | "Maximize" | "MinValue"
        | "MaxValue" | "ArgMin" | "ArgMax" | "NMinimize" | "NMaximize" | "NMinValue"
        | "NMaxValue" | "NArgMin" | "NArgMax" | "FindInstance" | "Derivative" | "Root" => (2, 3),
        "If" => (2, 4),
        "Outer"
        | "Nest"
        | "DSolve"
        | "DSolveValue"
        | "RSolve"
        | "RSolveValue"
        | "PolynomialQuotient"
        | "PolynomialRemainder"
        | "Resultant"
        | "Fit"
        | "PowerMod"
        | "LinearOptimization" => (3, 3),
        "FindFit" => (4, 4),
        "First"
        | "Last"
        | "Rest"
        | "Most"
        | "Length"
        | "Total"
        | "Reverse"
        | "DeleteDuplicates"
        | "Permutations"
        | "Mean"
        | "Median"
        | "Variance"
        | "StandardDeviation"
        | "Accumulate"
        | "Transpose"
        | "IdentityMatrix"
        | "DiagonalMatrix"
        | "Det"
        | "Inverse"
        | "Tr"
        | "Normalize"
        | "MatrixExp"
        | "Eigenvalues"
        | "Not"
        | "TrueQ"
        | "NumberQ"
        | "NumericQ"
        | "Normal"
        | "MatrixForm"
        | "Chop"
        | "Evaluate"
        | "Identity"
        | "Expand"
        | "ExpandAll"
        | "Together"
        | "Cancel"
        | "Factor"
        | "Sinc"
        | "Boole"
        | "QuantityUnit"
        | "Head"
        | "LeafCount"
        | "Quiet"
        | "Chance"
        | "Average"
        | "Numerator"
        | "Denominator"
        | "TrigExpand"
        | "TrigReduce"
        | "Eigenvectors"
        | "Eigensystem"
        | "RowReduce"
        | "MatrixRank"
        | "NullSpace"
        | "SingularValueList"
        | "PositiveDefiniteMatrixQ"
        | "SymmetricMatrixQ"
        | "OrthogonalMatrixQ"
        | "PossibleZeroQ"
        | "PrimeQ"
        | "FactorInteger"
        | "Divisors"
        | "Fibonacci"
        | "BitNot"
        | "EvenQ"
        | "OddQ"
        | "RootMeanSquare"
        | "GeometricMean"
        | "HarmonicMean"
        | "ExponentialDistribution"
        | "BernoulliDistribution"
        | "PoissonDistribution"
        | "GeometricDistribution"
        | "DiscreteUniformDistribution" => (1, 1),
        _ if EACH.contains(&head) => (1, 1),
        _ => return None,
    })
}

// An extra input changes what Wolfram works out, so none may be passed over
fn count_inputs(head: &str, n: usize) -> Result<()> {
    let Some((few, many)) = inputs(head) else {
        return Ok(());
    };
    ensure!(
        n >= few,
        "{head} needs {few} input{}",
        if few == 1 { "" } else { "s" }
    );
    if n > many {
        return Err(uncovered(&format!("{head} with {n} inputs")));
    }
    Ok(())
}

// Reads a small part of Wolfram's language. Anything else stops with an error, never with a guess.
#[derive(Default)]
pub struct Machine {
    vars: HashMap<Name, Expr>,
    rules: HashMap<Name, (Vec<Name>, Expr)>,
    pub facts: Facts,
    // How each answer was checked
    pub notes: Vec<String>,
    // Trouble that Quiet may drop. Anything left at the end is a failure
    pub trouble: Vec<String>,
    // Show 1.25 instead of 5/4
    pub decimals: bool,
    // Some numbers were rounded on the way
    pub rounded: bool,
    // A solver or a claim is being read, and it has to see every gap in a formula
    strict: bool,
    pub seconds: f64,
    // Where the stack was at the start
    top: usize,
}

// Says why a formula without letters has no number
fn no_value(e: &Expr) -> anyhow::Error {
    let mut unknown = None;
    e.swap_with(&mut |p| {
        if matches!(p, Call(h, _) if h.starts_with(|c: char| c.is_lowercase())) {
            unknown = Some(p.head().to_string());
        }
        None
    });
    match unknown {
        Some(h) => {
            anyhow!("{h}[...] is not known here. Wolfram's own names start with a capital letter")
        }
        None => {
            let mut real = Real::new(400);
            match real.value(e, &Point::new()) {
                Some(_) => anyhow!("{} is too close to 0 to work out", clip(e)),
                None if real.huge => anyhow!("{} is too large to write out", clip(e)),
                None => anyhow!("{} has no real value", clip(e)),
            }
        }
    }
}

pub fn uncovered(what: &str) -> anyhow::Error {
    anyhow!("{what} is not covered here")
}

// C and Python take any number but 0 as true, and count true as 1. Here the two stay apart
pub const NOT_A_NUMBER: &str = "True and False are not numbers here. Write Boole[x > 0] for 1 or 0";

fn is_number(e: &Expr) -> bool {
    e.num().is_some()
        || e.infinite()
        || matches!(e, Sym(s) if CONSTANTS.contains(&&**s))
        || EACH.contains(&e.head())
        || matches!(e.head(), "Max" | "Min")
}

fn can_hold(e: &Expr) -> Result<()> {
    ensure!(
        !is_number(e),
        "A number is not true or false here. Write a test such as x != 0"
    );
    Ok(())
}

// Total and others add entries up without a look at each
pub fn counts_truth(e: &Expr) -> bool {
    is_number(e) && e.args().iter().any(true_or_false) || e.args().iter().any(counts_truth)
}

// Fill in parts without working anything out yet
fn fill(e: &Expr, pairs: &[(Expr, Expr)]) -> Expr {
    if let Some(p) = pairs.iter().find(|p| p.0 == *e) {
        return p.1.clone();
    }
    let Call(h, args) = e else {
        return e.clone();
    };
    let mut args: Vec<Expr> = args.iter().map(|a| fill(a, pairs)).collect();
    // f[x] /. f -> Sin replaces the function
    match pairs.iter().find(|p| matches!(&p.0, Sym(s) if s == h)) {
        Some((_, Sym(new))) => Call(new.clone(), args),
        Some((_, new)) => {
            args.insert(0, new.clone());
            raw("Invoke", args)
        }
        None => Call(h.clone(), args),
    }
}

// The slots of a pure function. A function inside it keeps its own
fn fill_slots(e: &Expr, given: &[Expr]) -> Result<Expr> {
    Ok(match e {
        Call(h, args) if &**h == "Slot" => {
            let i = args[0].whole().unwrap_or(0) as usize;
            given
                .get(i.wrapping_sub(1))
                .cloned()
                .ok_or_else(|| anyhow!("The function needs {i} inputs"))?
        }
        Call(h, args) if &**h == "Function" && args.len() == 1 => Call(h.clone(), args.clone()),
        Call(h, args) => {
            let mut out = vec![];
            for a in args {
                out.push(fill_slots(a, given)?);
            }
            Call(h.clone(), out)
        }
        _ => e.clone(),
    })
}

fn items<'a>(e: &'a Expr, what: &str) -> Result<&'a [Expr]> {
    ensure!(e.is("List"), "{what} needs a list, not {e}");
    Ok(e.args())
}

// (-2)^x has no slope and no area in x
fn smooth(f: &Expr, x: &Expr, facts: &Facts) -> Result<()> {
    let bad = |p: &Expr| p.args()[1].has(x) && facts.is_negative(&p.args()[0]);
    patchy(f, &bad).map_or(Ok(()), |why| Err(anyhow!(why)))
}

fn known_letter(e: &Expr) -> Result<&Name> {
    match e {
        Sym(s) if !e.letters().is_empty() => Ok(s),
        Sym(s) => bail!("{s} already means something in Wolfram's language. Use another letter"),
        _ => bail!("{e} is not a letter. It may already have a value"),
    }
}

// The third input of Solve and the like. Every letter is a real number here
pub fn domain(given: Option<&Expr>) -> Result<()> {
    match given {
        None => Ok(()),
        Some(d) if d.is_sym("Reals") => Ok(()),
        Some(d) if d.is_sym("Integers") => bail!("Whole numbers are not covered. Use Z3 for those"),
        Some(d) if d.is_sym("Complexes") => {
            bail!("Complex numbers are not covered. Use SymPy for those")
        }
        Some(d) => Err(uncovered(&format!("The domain {d}"))),
    }
}

// A letter is real. Whether it is whole stays open, so that Assumptions can say so
fn element(x: &Expr, of: &Expr) -> Result<Expr> {
    if x.is("List") || x.is("Alternatives") {
        let mut all = vec![];
        for a in x.args() {
            all.push(element(a, of)?);
        }
        return Ok(join("And", all));
    }
    Ok(match (&of.to_string()[..], x) {
        ("Reals", x) if x.infinite() || x.undefined() => truth(false),
        ("Reals", x) => {
            let missing =
                gaps(x).ok_or_else(|| uncovered(&format!("The real domain of {}", clip(x))))?;
            join("And", missing.iter().map(negate).collect())
        }
        ("PositiveReals", x) => match sign_of(x) {
            Some(sign) => truth(sign > 0),
            None => raw("Less", vec![int(0), x.clone()]),
        },
        ("Integers", Num(n)) => truth(n.is_int()),
        ("Rationals", Num(_)) => truth(true),
        (_, x) if x.letters().is_empty() => {
            return Err(uncovered(&format!("Whether {} is in {of}", clip(x))));
        }
        ("Integers", x) if !matches!(x, Sym(_)) => {
            bail!(
                "An integer expression does not make each letter an integer. Give the domain of each letter"
            );
        }
        _ => raw("Element", vec![x.clone(), of.clone()]),
    })
}

// A count such as the 3 in Take[list, 3]
fn whole(e: &Expr, what: &str) -> Result<usize> {
    let n = e.whole().and_then(|n| usize::try_from(n).ok());
    n.ok_or_else(|| uncovered(&format!("{what} with {} as a count", clip(e))))
}

// The part of a list that 2, -2 or {2, 4} means, from its first entry up to the one after its last
fn stretch(spec: &Expr, count: usize) -> Option<(usize, usize)> {
    let count = count as i64;
    let at = |e: &Expr| e.whole().map(|n| if n < 0 { count + n } else { n - 1 });
    let (a, b) = match spec.args() {
        [] => match spec.whole()? {
            n if n < 0 => (count + n, count),
            n => (0, n),
        },
        [one] => (at(one)?, at(one)? + 1),
        [from, to] => (at(from)?, at(to)? + 1),
        _ => return None,
    };
    (0 <= a && a <= b && b <= count).then_some((a as usize, b as usize))
}

// a | b stands for either one
fn choices(e: &Expr) -> &[Expr] {
    if e.is("Alternatives") {
        e.args()
    } else {
        std::slice::from_ref(e)
    }
}

// {x, 1, 5} or a plain list of letters
pub fn letter_list(e: &Expr) -> Vec<Expr> {
    if e.is("List") {
        e.args().to_vec()
    } else {
        vec![e.clone()]
    }
}

impl Machine {
    pub fn new(seconds: f64, decimals: bool) -> Machine {
        Machine {
            seconds,
            decimals,
            top: from_ref(&seconds).addr(),
            ..Default::default()
        }
    }

    pub fn note(&mut self, head: &str, known: &Known) {
        self.say(format!("{head}: {}", known.text()));
    }

    pub fn say(&mut self, text: String) {
        if !self.notes.contains(&text) {
            self.notes.push(text);
        }
    }

    pub fn run(&mut self, e: &Expr) -> Result<Expr> {
        // A function that calls itself without an end comes by here every time
        ensure!(
            self.top.abs_diff(from_ref(&e).addr()) < STACK / 4 * 3,
            "This nests too deeply. A function that calls itself needs a case where it stops"
        );
        let Call(head, args) = e else {
            return Ok(match e {
                Sym(s) => match self.vars.get(s) {
                    Some(v) => v.clone(),
                    None if &**s == "GoldenRatio" => {
                        (int(1) + pow(int(5), super::expr::ratio(1, 2))) / int(2)
                    }
                    None if &**s == "Degree" => sym("Pi") / int(180),
                    None if &**s == "I" => {
                        bail!(
                            "I is the imaginary unit in Wolfram's language, and only real numbers are covered here. Use another letter"
                        )
                    }
                    None => e.clone(),
                },
                _ => e.clone(),
            });
        };
        match &**head {
            "CompoundExpression" => {
                let mut last = sym("Null");
                for a in args {
                    last = self.run(a)?;
                }
                Ok(last)
            }
            "Set" | "SetDelayed" if args.len() == 2 => self.set(&args[0], &args[1]),
            "Module" | "Block" | "With" if args.len() == 2 => self.block(&args[0], &args[1]),
            "Function" | "Pattern" | "Condition" | "Slot" => Ok(e.clone()),
            "Quiet" if args.len() == 1 => {
                let (count, notes) = (self.trouble.len(), self.notes.len());
                let out = self.run(&args[0]);
                self.trouble.truncate(count);
                out.or_else(|_| {
                    self.notes.truncate(notes);
                    Ok(sym("$Failed"))
                })
            }
            "If" if (2..=4).contains(&args.len()) => {
                let test = self.run(&args[0])?;
                if test.is_sym("True") {
                    return self.run(&args[1]);
                }
                let open = !test.is_sym("False");
                // A choice that stays open is a formula with two cases, as long as neither side sets a name
                if open && args.len() == 3 && !e.has_head(&["Set", "SetDelayed"]) {
                    let pair = list(vec![self.run(&args[1])?, test]);
                    let other = self.run(&args[2])?;
                    return self.apply("Piecewise", vec![list(vec![pair]), other]);
                }
                ensure!(
                    !open || args.len() == 4,
                    "Whether {test} holds is not known"
                );
                args.get(if open { 3 } else { 2 })
                    .map_or(Ok(sym("Null")), |a| self.run(a))
            }
            "Table" if args.len() > 1 => self.table(&args[0], &args[1..]),
            "Sum" if args.len() > 1 => {
                let mut all = vec![];
                for a in args {
                    all.push(if a.is("Rule") {
                        self.run(a)?
                    } else {
                        a.clone()
                    });
                }
                let (plain, facts) = self.options(head, all)?;
                let old = std::mem::replace(&mut self.facts, facts);
                let out = self.sum(&plain[0], &plain[1..]);
                self.facts = old;
                out
            }
            "NSum" if args.len() > 1 => {
                let (count, notes) = (self.trouble.len(), self.notes.len());
                match self.run(&raw("Sum", args.clone())) {
                    Ok(e) => self.numeric(&e, 17),
                    Err(e) => {
                        self.trouble.truncate(count);
                        self.notes.truncate(notes);
                        self.endless_sum(args).ok_or(e)
                    }
                }
            }
            // A number can often be had where an exact form cannot
            "N" if (1..=2).contains(&args.len())
                && (args[0].is("Sum") && args[0].args().len() == 2
                    || args[0].is("Integrate")
                        && matches!(args[0].args(), [_, r] if r.is("List"))) =>
            {
                let (count, notes) = (self.trouble.len(), self.notes.len());
                let first = self.run(&args[0]);
                let value = match first {
                    Ok(e) => e,
                    Err(e) => {
                        self.trouble.truncate(count);
                        self.notes.truncate(notes);
                        let plain = args[0].args().to_vec();
                        let rough = if args[0].is("Sum") {
                            self.endless_sum(&plain)
                        } else {
                            self.run(&raw("NIntegrate", plain)).ok()
                        };
                        return rough.ok_or(e);
                    }
                };
                let mut ready = vec![value];
                for a in &args[1..] {
                    ready.push(self.run(a)?);
                }
                self.apply(head, ready)
            }
            "Product" if args.len() > 1 => {
                let all = self.table(&args[0], &args[1..])?;
                let mut flat = vec![];
                flatten(&all, usize::MAX, &mut flat);
                self.arithmetic("Times", flat)
            }
            "Assuming" if args.len() == 2 => {
                let when = self.run(&args[0])?;
                let old = self.facts.clone();
                self.facts.learn(&when);
                let out = self.run(&args[1]);
                self.facts = old;
                out
            }
            "Count" | "Cases" | "MemberQ" if args.len() == 2 => {
                let all = self.run(&args[0])?;
                let (pattern, give) = match &args[1] {
                    Call(h, r) if &**h == "Rule" => (&r[0], Some(&r[1])),
                    p => (p, None),
                };
                let mut out = vec![];
                for item in items(&all, head)? {
                    if let Some(pairs) = self.fits(pattern, item)? {
                        out.push(match give {
                            Some(g) => self.run(&fill(g, &pairs))?,
                            None => item.clone(),
                        });
                    }
                }
                Ok(match &**head {
                    "Count" => int(out.len() as i64),
                    "MemberQ" => truth(!out.is_empty()),
                    _ => list(out),
                })
            }
            // A roll is random, so its parts must not be worked out one by one
            "Chance" if args.len() == 1 => {
                let e = self.open(&args[0]);
                let out = chance::chance(self, &e)?;
                self.say("Chance: exact count over every roll.".into());
                Ok(out)
            }
            "Average" if args.len() == 1 => {
                let e = self.open(&args[0]);
                let out = chance::mean(self, &e)?;
                self.say("Average: exact, weighed over every roll.".into());
                Ok(out)
            }
            _ => {
                let name = &**head;
                let form = FORMS.contains(&name);
                let solver = SOLVERS.contains(&name) && !form;
                let claim = form && args.first().is_some_and(is_claim);
                let before = self.strict;
                self.strict |= solver || claim || matches!(name, "ForAll" | "Exists");
                let ready: Result<Vec<Expr>> = args.iter().map(|a| self.run(a)).collect();
                self.strict = before;
                match self.vars.get(head).cloned() {
                    Some(f) => self.invoke(&f, ready?),
                    None => self.apply(head, ready?),
                }
            }
        }
    }

    // Values filled in, nothing worked out
    fn open(&self, e: &Expr) -> Expr {
        let pairs: Vec<(Expr, Expr)> = self
            .vars
            .iter()
            .map(|(k, v)| (Sym(k.clone()), v.clone()))
            .collect();
        fill(e, &pairs)
    }

    fn set(&mut self, to: &Expr, from: &Expr) -> Result<Expr> {
        // A roll has no value yet, so what is said about it waits for Chance
        let value = |m: &mut Machine| {
            if chance::has_roll(from) {
                Ok(m.open(from))
            } else {
                m.run(from)
            }
        };
        match to {
            Sym(s) => {
                let v = value(self)?;
                known_letter(to)?;
                ensure!(
                    inputs(s).is_none(),
                    "{s} already means something in Wolfram's language. Use another letter"
                );
                self.vars.insert(s.clone(), v.clone());
                Ok(v)
            }
            Call(h, names) if &**h == "List" => {
                let v = value(self)?;
                let all = items(&v, "Setting several letters")?;
                ensure!(all.len() == names.len(), "{to} and {v} differ in length");
                for (n, x) in names.iter().zip(all) {
                    self.vars.insert(known_letter(n)?.clone(), x.clone());
                }
                Ok(v)
            }
            Call(h, all)
                if all.iter().all(|a| a.is("Pattern") && a.args().len() == 1)
                    && !from.is("Condition") =>
            {
                ensure!(
                    inputs(h).is_none(),
                    "{h} already means something in Wolfram's language. Use another name"
                );
                let mut names = vec![];
                for a in all {
                    names.push(known_letter(&a.args()[0])?.clone());
                }
                self.rules.insert(h.clone(), (names, from.clone()));
                Ok(sym("Null"))
            }
            _ => Err(uncovered("This way of setting a value")),
        }
    }

    fn block(&mut self, locals: &Expr, body: &Expr) -> Result<Expr> {
        let old = self.vars.clone();
        for l in items(locals, "Module")? {
            if l.is("Set") {
                self.set(&l.args()[0], &l.args()[1])?;
            } else {
                self.vars.remove(known_letter(l)?);
            }
        }
        let out = self.run(body);
        self.vars = old;
        out
    }

    fn with_value(
        &mut self,
        letter: &Name,
        v: Expr,
        body: &mut dyn FnMut(&mut Machine) -> Result<Expr>,
    ) -> Result<Expr> {
        let old = self.vars.insert(letter.clone(), v);
        let out = body(self);
        match old {
            Some(v) => self.vars.insert(letter.clone(), v),
            None => self.vars.remove(letter),
        };
        out
    }

    fn table(&mut self, body: &Expr, ranges: &[Expr]) -> Result<Expr> {
        let Some((first, rest)) = ranges.split_first() else {
            return self.run(body);
        };
        let (letter, values) = self.values(first)?;
        let mut out = vec![];
        for v in values {
            out.push(self.with_value(&letter, v, &mut |m| m.table(body, rest))?);
        }
        Ok(list(out))
    }

    // Every value of {i, 1, 5} and its other forms
    fn values(&mut self, range: &Expr) -> Result<(Name, Vec<Expr>)> {
        if !range.is("List") {
            let n = self.run(range)?;
            return Ok(("$".into(), count_up(&int(1), &n, &int(1))?));
        }
        let args = range.args();
        let mut ends = vec![];
        for a in &args[1..] {
            ends.push(self.run(a)?);
        }
        let letter = known_letter(&args[0])?.clone();
        let values = match &ends[..] {
            [e] if e.is("List") => e.args().to_vec(),
            [n] => count_up(&int(1), n, &int(1))?,
            [a, b] => count_up(a, b, &int(1))?,
            [a, b, step] => count_up(a, b, step)?,
            _ => bail!("Cannot read the range {range}"),
        };
        Ok((letter, values))
    }

    fn sum(&mut self, body: &Expr, ranges: &[Expr]) -> Result<Expr> {
        let (first, rest) = ranges.split_first().unwrap();
        let args = items(first, "Sum")?;
        let letter = known_letter(&args[0])?.clone();
        let mut ends = vec![];
        for a in &args[1..] {
            ends.push(self.run(a)?);
        }
        if ends.len() == 1 && !ends[0].is("List") {
            ends.insert(0, int(1));
        }
        let plain = ends.len() != 2 || ends.iter().all(|e| e.num().is_some());
        let short = ends.len() != 2 || {
            let gap = (&ends[1] - &ends[0]).whole();
            gap.is_some_and(|g| g < 20_000)
        };
        if plain && short {
            let (_, values) = self.values(first)?;
            let mut out = vec![];
            for v in values {
                out.push(self.with_value(&letter, v, &mut |m| {
                    if rest.is_empty() {
                        m.run(body)
                    } else {
                        m.sum(body, rest)
                    }
                })?);
            }
            self.say("Sum: every term was added.".into());
            return self.apply("Plus", out);
        }
        let old = self.vars.remove(&letter);
        let f = if rest.is_empty() {
            self.run(body)
        } else {
            self.sum(body, rest)
        };
        if let Some(v) = old {
            self.vars.insert(letter.clone(), v);
        }
        let (out, known) = sum::sum(&f?, &Sym(letter), &ends[0], &ends[1], &self.facts)
            .map_err(|e| anyhow!("Sum: {e}"))?;
        self.note("Sum", &known);
        Ok(out)
    }

    // A sum without end as a plain number
    fn endless_sum(&mut self, args: &[Expr]) -> Option<Expr> {
        let [body, range] = args else { return None };
        let [k, lo, hi] = range.args() else {
            return None;
        };
        let (lo, hi) = (self.run(lo).ok()?, self.run(hi).ok()?);
        let Sym(name) = k else { return None };
        if !hi.infinite() || hi.leading_minus() {
            return None;
        }
        let old = self.vars.remove(name);
        let f = self.run(body);
        if let Some(v) = old {
            self.vars.insert(name.clone(), v);
        }
        let (v, digits, _) = sum::number(&f.ok()?, k, &lo).ok()?;
        self.rounded = true;
        self.say(format!(
            "NSum: two ways to close in on it agree to {digits} digits."
        ));
        plain_number(&v, digits.min(20))
    }

    // The letters of a pattern when it fits
    fn fits(&mut self, pattern: &Expr, item: &Expr) -> Result<Option<Vec<(Expr, Expr)>>> {
        match pattern {
            Call(h, args) if &**h == "Pattern" => {
                if let Some(kind) = args.get(1)
                    && !self.has_kind(item, &kind.to_string())?
                {
                    return Ok(None);
                }
                Ok(Some(vec![(args[0].clone(), item.clone())]))
            }
            // 1 | 2 fits either
            Call(h, args) if &**h == "Alternatives" => {
                for a in args {
                    let found = self.fits(a, item)?;
                    if found.is_some() {
                        return Ok(found);
                    }
                }
                Ok(None)
            }
            Call(h, args) if &**h == "Condition" => {
                let Some(pairs) = self.fits(&args[0], item)? else {
                    return Ok(None);
                };
                let test = self.run(&fill(&args[1], &pairs))?;
                Ok(test.is_sym("True").then_some(pairs))
            }
            Call(h, args) if pattern.has_head(&["Pattern"]) => {
                let Call(other, parts) = item else {
                    return Ok(None);
                };
                if h != other || args.len() != parts.len() {
                    return Ok(None);
                }
                let mut all = vec![];
                for (p, x) in args.iter().zip(parts) {
                    match self.fits(p, x)? {
                        Some(pairs) => all.extend(pairs),
                        None => return Ok(None),
                    }
                }
                Ok(Some(all))
            }
            _ => Ok((self.run(pattern)? == *item).then(Vec::new)),
        }
    }

    // Whether x is an Integer, a List and so on
    fn has_kind(&self, x: &Expr, kind: &str) -> Result<bool> {
        // 3.0 and 3 are one number here, and so are 0.5 and 1/2
        if matches!(kind, "Integer" | "Real" | "Rational") && self.decimals {
            return Err(uncovered("Telling 3.0 from 3"));
        }
        Ok(match x {
            Num(n) => kind == if n.is_int() { "Integer" } else { "Rational" },
            Sym(_) => kind == "Symbol",
            x => x.is(kind),
        })
    }

    // Use a function on ready inputs
    pub fn invoke(&mut self, f: &Expr, args: Vec<Expr>) -> Result<Expr> {
        match f {
            Sym(s) => self.apply(s, args),
            Call(h, parts) if &**h == "Function" => {
                let body = if parts.len() == 1 {
                    fill_slots(&parts[0], &args)?
                } else {
                    let names = letter_list(&parts[0]);
                    ensure!(
                        names.len() <= args.len(),
                        "The function needs {} inputs",
                        names.len()
                    );
                    let pairs: Vec<(Expr, Expr)> = names.into_iter().zip(args).collect();
                    fill(&parts[1], &pairs)
                };
                self.run(&body)
            }
            // f[a][b] with a derivative, as in f'[x]
            Call(h, parts) if &**h == "Derivative" && parts.len() == 2 => {
                let mut all = parts.clone();
                all.extend(args);
                self.apply("Derivative", all)
            }
            _ => bail!("{f} is not a function"),
        }
    }

    // Splits off options such as Assumptions -> x > 0, and gives the facts to work with
    fn options(&self, head: &str, args: Vec<Expr>) -> Result<(Vec<Expr>, Facts)> {
        let first = inputs(head).map_or(0, |n| n.0);
        let (mut plain, mut facts, mut side) = (vec![], self.facts.clone(), None);
        for (i, a) in args.into_iter().enumerate() {
            let name = if a.is("Rule") {
                a.args()[0].to_string()
            } else {
                String::new()
            };
            // X -> 0 in Limit is the place, not an option
            if i < first || !name.starts_with(char::is_uppercase) {
                plain.push(a);
                continue;
            }
            let value = &a.args()[1];
            match &name[..] {
                "Assumptions" => facts.learn(value),
                "Direction" if head == "Limit" => side = Some(value.clone()),
                // Rounded answers here have 20 digits
                "WorkingPrecision" if value.whole().is_some_and(|n| n <= 20) => {}
                name if PASSED.contains(&name) => {}
                name => return Err(uncovered(&format!("The option {name} -> {value}"))),
            }
        }
        count_inputs(head, plain.len())?;
        plain.extend(side);
        Ok((plain, facts))
    }

    fn arithmetic(&mut self, head: &str, args: Vec<Expr>) -> Result<Expr> {
        if let Some(n) = args.iter().find(|a| a.is("List")).map(|a| a.args().len()) {
            ensure!(
                args.iter().all(|a| !a.is("List") || a.args().len() == n),
                "The lists differ in length"
            );
            let mut out = vec![];
            for i in 0..n {
                let part = args
                    .iter()
                    .map(|a| {
                        if a.is("List") {
                            a.args()[i].clone()
                        } else {
                            a.clone()
                        }
                    })
                    .collect();
                out.push(self.arithmetic(head, part)?);
            }
            return Ok(list(out));
        }
        ensure!(!args.iter().any(true_or_false), "{NOT_A_NUMBER}");
        if args.iter().any(|a| a.is("Quantity")) {
            return units::combine(head, &args).or_else(|e| {
                self.trouble.push(e.to_string());
                Ok(raw(head, args))
            });
        }
        match (head, &args[..]) {
            ("Floor" | "Ceiling" | "Round", [x, step]) => {
                return Ok(step * call(head, vec![x / step]));
            }
            // Towards 0, where Floor goes down
            ("IntegerPart" | "FractionalPart", [x]) => {
                let floor = raw("Floor", vec![raw("Abs", vec![x.clone()])]);
                let cut = self.run(&raw("Times", vec![raw("Sign", vec![x.clone()]), floor]))?;
                return Ok(if head == "IntegerPart" { cut } else { x - cut });
            }
            ("Ramp", [x]) => return self.run(&raw("Max", vec![int(0), x.clone()])),
            ("Haversine", [x]) => return Ok(pow(call("Sin", vec![x / int(2)]), int(2))),
            ("Mod", [x, n, from]) => {
                let turned = self.arithmetic(head, vec![x - from, n.clone()])?;
                return Ok(from + turned);
            }
            // 3 Pi around a circle of 2 Pi
            ("Mod", [x, n]) if x.letters().is_empty() && n.letters().is_empty() => {
                let turns = self.arithmetic("Floor", vec![x / n])?;
                if turns.num().is_some() {
                    return Ok(x - n * turns);
                }
            }
            // Exact numbers such as Pi have a plain floor and sign too
            ("Floor" | "Ceiling" | "Round", [x]) if x.num().is_none() && x.letters().is_empty() => {
                if let Some(n) = stepped(head, x) {
                    return Ok(n);
                }
            }
            ("Sign" | "Abs", [x])
                if x.num().is_none() && x.letters().is_empty() && !x.infinite() =>
            {
                if gaps(x).is_none_or(|g| g.is_empty())
                    && let Some(s) = sign_of(x)
                {
                    let s = int(s.into());
                    return Ok(if head == "Sign" { s } else { s * x });
                }
            }
            _ => {}
        }
        if let ("UnitStep" | "HeavisideTheta", [Num(n)]) = (head, &args[..])
            && !(n.is_zero() && head == "HeavisideTheta")
        {
            return Ok(int(i64::from(!super::expr::negative(n))));
        }
        Ok(super::gaps::evaluate(head, args))
    }

    // Decide a comparison when both sides are plain numbers
    pub fn compare(&mut self, head: &str, a: &Expr, b: &Expr) -> Result<Expr> {
        if a.is("List") && b.is("List") {
            ensure!(
                matches!(head, "Equal" | "Unequal"),
                "Lists cannot be put in order"
            );
            if a.args().len() != b.args().len() {
                return Ok(truth(head == "Unequal"));
            }
            let mut all = vec![];
            for (x, y) in a.args().iter().zip(b.args()) {
                all.push(self.compare("Equal", x, y)?);
            }
            let same = join("And", all);
            return Ok(if head == "Equal" { same } else { negate(&same) });
        }
        if a.is("Quantity") || b.is("Quantity") {
            let both = vec![a.clone(), b.clone()];
            return match units::combine(head, &both) {
                Ok(e) if e.args().len() == 2 => {
                    self.compare(head, &e.args()[0].clone(), &e.args()[1].clone())
                }
                Ok(e) => Ok(e),
                Err(e) => {
                    self.trouble.push(e.to_string());
                    Ok(raw(head, both))
                }
            };
        }
        let same = matches!(head, "Equal" | "Unequal");
        for (one, other) in [(a, b), (b, a)] {
            let mixed = true_or_false(one) && (!same || is_number(other));
            ensure!(!mixed, "{NOT_A_NUMBER}");
        }
        let settled = |e: &Expr| e.is_sym("True") || e.is_sym("False");
        if settled(a) && settled(b) {
            return Ok(truth((a == b) == (head == "Equal")));
        }
        let e = raw(head, vec![a.clone(), b.clone()]);
        for (side, v) in [("left", a), ("right", b)] {
            let never = v.is_sym("Indeterminate") || v.is_sym("ComplexInfinity");
            ensure!(!never, "The {side} side of {} never has a value", clip(&e));
        }
        if a.undefined() || b.undefined() {
            return Ok(e);
        }
        if a == b {
            if gaps(a).is_some_and(|g| !g.is_empty()) {
                return Ok(e);
            }
            return Ok(truth(matches!(head, "Equal" | "LessEqual")));
        }
        if matches!((a, b), (Str(_), Str(_))) {
            return Ok(truth(head == "Unequal"));
        }
        // Subtraction can cancel even a term that never had a value.
        if !e.letters().is_empty() || gaps(&e).is_some_and(|g| !g.is_empty()) {
            return Ok(e);
        }
        let gap = b - a;
        let order = match (end_sign(a), end_sign(b)) {
            (0, 0) => match sign_of(&gap) {
                Some(s) => s,
                None => return Ok(e),
            },
            (p, q) => (q - p).signum(),
        };
        if order == 0 && gap.num().is_none() {
            self.say(match is_zero_expr(&gap, &Facts::default()) {
                Verdict::Proven => format!("{head}: Proven: both sides have the same exact form."),
                _ => format!(
                    "{head}: both sides match to 900 digits. That is strong evidence, not a proof."
                ),
            });
        }
        Ok(truth(match head {
            "Less" => order > 0,
            "LessEqual" => order >= 0,
            "Equal" => order == 0,
            _ => order != 0,
        }))
    }

    pub fn numeric(&mut self, e: &Expr, digits: usize) -> Result<Expr> {
        self.rounded = true;
        self.decimals = true;
        if e.infinite() || matches!(e, Str(_)) {
            return Ok(e.clone());
        }
        if let Call(h, args) = e
            && matches!(
                &**h,
                "List"
                    | "Rule"
                    | "And"
                    | "Or"
                    | "Less"
                    | "LessEqual"
                    | "Equal"
                    | "Unequal"
                    | "Quantity"
            )
        {
            let mut out = vec![];
            for a in args {
                out.push(self.numeric(a, digits)?);
            }
            return Ok(Call(h.clone(), out));
        }
        if e.letters().is_empty() && !matches!(e, Sym(s) if s.starts_with('$')) {
            let v = settled(e, &Point::new(), digits + 10).ok_or_else(|| no_value(e))?;
            ensure!(
                is_zero(&v) || size(&v).abs() < 1 << 30,
                "{} is too large or too small to write out",
                clip(e)
            );
            return self.run(&parse::parse(&name::decimal(&v, digits))?);
        }
        let mut failed = None;
        let out = e.swap_with(&mut |p| {
            if p.letters().is_empty() && p.whole().is_none() {
                return match self.numeric(p, digits) {
                    Ok(v) => Some(v),
                    Err(e) => {
                        failed = Some(e);
                        Some(p.clone())
                    }
                };
            }
            None
        });
        failed.map_or(Ok(out), Err)
    }

    // A shorter form that still gives the same numbers
    pub fn short(&self, e: &Expr, facts: &Facts) -> Expr {
        let s = simplify(e, facts);
        if s == *e || s.undefined() || agrees(e, &s, facts) {
            s
        } else {
            e.clone()
        }
    }

    fn simplify(&mut self, e: &Expr, facts: &Facts) -> Result<Expr> {
        let Call(h, args) = e else {
            return Ok(e.clone());
        };
        match &**h {
            "List" | "Rule" => {
                let mut out = vec![];
                for a in args {
                    out.push(self.simplify(a, facts)?);
                }
                Ok(Call(h.clone(), out))
            }
            "Equal" | "Unequal" => {
                if args[0].is("List") && args[1].is("List") {
                    let pairs = args[0].args().iter().zip(args[1].args());
                    ensure!(
                        args[0].args().len() == args[1].args().len(),
                        "The lists differ in length"
                    );
                    let mut all = vec![];
                    for (x, y) in pairs {
                        all.push(self.simplify(&raw("Equal", vec![x.clone(), y.clone()]), facts)?);
                    }
                    let same = join("And", all);
                    return Ok(if &**h == "Equal" { same } else { negate(&same) });
                }
                let gap = &args[0] - &args[1];
                let verdict = is_zero_expr(&gap, facts);
                if let Verdict::False(_) = verdict {
                    let sign = facts.sign(&simplify(&gap, facts));
                    if sign.0 > 0 || sign.1 < 0 || gap.letters().is_empty() {
                        let how = "Proven: the sides always differ.";
                        if &**h == "Unequal" {
                            return self.holds(e, facts, how);
                        }
                        if !gap.letters().is_empty() {
                            self.say(format!("Simplify: {how}"));
                        }
                        return Ok(truth(false));
                    }
                }
                let miss = match &verdict {
                    Verdict::False(at) => check_miss(&args[0], &args[1], at, facts)
                        .or_else(|| first_miss(&args[0], &args[1], facts)),
                    Verdict::Proven | Verdict::Likely(_) => first_miss(&args[0], &args[1], facts),
                    _ => None,
                };
                match (verdict, miss) {
                    (_, Some(miss @ Miss::Apart(_))) => self.missed(e, &miss, facts),
                    (Verdict::Proven, _) => self.level(e, facts),
                    (Verdict::False(_) | Verdict::Likely(_), Some(miss)) => {
                        self.missed(e, &miss, facts)
                    }
                    (Verdict::Likely(n), None) => bail!(
                        "Simplify: not settled. Both sides match to {n} digits at every place tried, which is strong evidence and no proof"
                    ),
                    (Verdict::False(_), None) | (Verdict::Unsure, _) => {
                        let out = self.short_sides(e, facts)?;
                        if !out.is_sym("True") && !out.is_sym("False") {
                            self.say(
                                "Simplify: whether both sides are the same is not settled.".into(),
                            );
                        }
                        Ok(out)
                    }
                }
            }
            "Less" | "LessEqual" => {
                let gap = &args[1] - &args[0];
                let s = facts.sign(&gap);
                let strict = &**h == "Less";
                let known = "Proven: the sign follows from the assumptions.";
                if s.0 > 0 || s.0 == 0 && !strict {
                    return self.holds(e, facts, known);
                }
                if s.1 < 0 || s.1 == 0 && strict {
                    self.say(format!("Simplify: {known}"));
                    return Ok(truth(false));
                }
                if let Settled::Always(how) = self.settle(e, facts, self.seconds.min(3.0)) {
                    return self.holds(e, facts, &how);
                }
                self.short_sides(e, facts)
            }
            "And" | "Or" | "Not" => {
                let mut out = vec![];
                for a in args {
                    out.push(self.simplify(a, facts)?);
                }
                self.apply(h, out)
            }
            _ => {
                let s = self.short(e, facts);
                if s.undefined() && !e.undefined() {
                    self.say(
                        "Simplify: a bottom in it is always 0, so it has no value anywhere.".into(),
                    );
                }
                let s = self.nought(&s, facts).unwrap_or(s);
                Ok(self.new_form("Simplify", e, s, facts))
            }
        }
    }

    // f - g for two forms of one thing is 0, even where no rule brings it down to that
    fn nought(&mut self, e: &Expr, facts: &Facts) -> Option<Expr> {
        if e.num().is_some() || e.undefined() {
            return None;
        }
        let value = |s| Real::new(200).value(e, &facts.sample(&e.letters(), s)?);
        let near = (1..=4).find_map(value)?;
        if size(&near) > -100 {
            return None;
        }
        self.say(match is_zero_expr(e, facts) {
            Verdict::Proven => "Simplify: Proven: it comes down to 0.".into(),
            Verdict::Likely(n) if e.letters().is_empty() => format!(
                "Simplify: it is 0 to {n} digits. That is strong evidence and no proof."
            ),
            Verdict::Likely(n) => {
                self.say(format!(
                    "Simplify: not settled. It is 0 to {n} digits at every place tried, which is strong evidence and no proof."
                ));
                return None;
            }
            _ => return None,
        });
        Some(int(0))
    }

    // Shows one place where two sides are not the same
    fn missed(&mut self, e: &Expr, miss: &Miss, facts: &Facts) -> Result<Expr> {
        let (Miss::Apart(at) | Miss::Blank(at, _)) = miss;
        let (p, q) = (settled(&e.args()[0], at, 15), settled(&e.args()[1], at, 15));
        let place = show_point(at);
        let shown = |v: &Option<Big>| v.as_ref().map(brief);
        self.say(match (miss, shown(&p), shown(&q)) {
            (Miss::Blank(_, first), a, b) => {
                let (side, other) = if *first { ("left", "right") } else { ("right", "left") };
                let v = a.or(b).unwrap_or("a number".into());
                format!("Simplify: not equal everywhere. At {place} the {side} side is {v} and the {other} side has no value. They match at every other place tried, so give the letters their range.")
            }
            (_, Some(a), Some(b)) => {
                let gap = settled(&(&e.args()[0] - &e.args()[1]), at, 15);
                let far = match gap.filter(|v| a == b && !is_zero(v)) {
                    Some(v) => format!(". They differ by {}", brief(&v)),
                    None => String::new(),
                };
                format!("Simplify: not equal in general. At {place} the sides are {a} and {b}{far}.")
            }
            _ => format!("Simplify: not equal in general. They differ at {place}."),
        });
        let sides: Vec<Expr> = e.args().iter().map(|a| self.short(a, facts)).collect();
        let out = if sides[0] == sides[1] {
            e.clone()
        } else if sides.iter().all(|s| s.letters().is_empty()) {
            self.compare(e.head(), &sides[0], &sides[1])?
        } else {
            raw(e.head(), sides)
        };
        Ok(self.with_gaps(e, out, facts))
    }

    // The shortest form of both sides can settle a comparison by itself
    fn short_sides(&mut self, e: &Expr, facts: &Facts) -> Result<Expr> {
        let (a, b) = (&e.args()[0], &e.args()[1]);
        let (a, b) = (self.short(a, facts), self.short(b, facts));
        if a == b && !a.undefined() {
            return self.level(e, facts);
        }
        let out = self.compare(e.head(), &a, &b)?;
        Ok(self.with_gaps(e, out, facts))
    }

    // Both sides are the same wherever they have a value
    fn level(&mut self, e: &Expr, facts: &Facts) -> Result<Expr> {
        let how = "Proven: both sides are the same.";
        if e.is("Equal") || e.is("LessEqual") {
            return self.holds(e, facts, how);
        }
        self.say(format!("Simplify: {how}"));
        Ok(truth(false))
    }

    // A claim that is right wherever every part has a value comes down to where that is
    fn holds(&mut self, e: &Expr, facts: &Facts, how: &str) -> Result<Expr> {
        self.say(format!("Simplify: {how}"));
        let Some(needs) = self.needs(e, facts) else {
            self.say("Simplify: that is wherever every part has a value. Where one has none is not known here.".into());
            return Ok(truth(true));
        };
        ensure!(
            !needs.is_sym("False"),
            "Simplify: a part of {} never has a value",
            clip(e)
        );
        if !needs.is_sym("True") {
            self.say("Simplify: it holds wherever every part has a value, and the answer says where that is.".into());
        }
        Ok(needs)
    }

    // A shorter claim, along with the gaps it would lose. x^2/x == 2 is x == 2 && x != 0
    fn with_gaps(&mut self, e: &Expr, out: Expr, facts: &Facts) -> Expr {
        if out.is_sym("False") || !loses_domain(e, &out) {
            return out;
        }
        let Some(needs) = self.needs(e, facts) else {
            return out;
        };
        let both = join("And", vec![out.clone(), needs.clone()]);
        if let [x] = both
            .letters()
            .into_iter()
            .map(Sym)
            .collect::<Vec<_>>()
            .as_slice()
        {
            let clear = join("Or", vec![negate(&out), needs]);
            if reduce::always(&clear, x) == Some(true) {
                return out;
            }
            if reduce::ranges(&both, x).is_some_and(|r| r.is_sym("False")) {
                return truth(false);
            }
        }
        both
    }

    // Another form can fill a gap, as x does for x^2/x at 0. A solver or a claim keeps the form that shows it
    fn new_form(&mut self, head: &str, from: &Expr, to: Expr, facts: &Facts) -> Expr {
        let (p, q) = (from.args(), to.args());
        if from.is("List") && to.is("List") && p.len() == q.len() {
            let mut out = vec![];
            for (a, b) in p.iter().zip(q) {
                out.push(self.new_form(head, a, b.clone(), facts));
            }
            return list(out);
        }
        if to.undefined() || !loses_domain(from, &to) {
            return to;
        }
        match self.needs(from, facts) {
            Some(needs) if needs.is_sym("True") => to,
            _ if self.strict => from.clone(),
            needs => {
                self.mention_gaps(head, needs);
                to
            }
        }
    }

    fn mention_gaps(&mut self, head: &str, needs: Option<Expr>) {
        let none = negate(&needs.unwrap_or(truth(false)));
        self.say(if none.is_sym("True") {
            format!("{head}: the input never has a value.")
        } else {
            format!("{head}: the input has no value where {none}.")
        });
    }

    // Det[{{1/x, 0}, {0, x}}] is 1, but not at 0, where 1/x has no value
    fn keep_gaps(&mut self, head: &str, from: &Expr, out: Expr, facts: &Facts) -> Expr {
        if out.is_sym("True") {
            return self.with_gaps(from, out, facts);
        }
        if out.is_sym("False") {
            return out;
        }
        let whole = attach(from.args(), out.clone());
        if whole == out {
            return out;
        }
        match self.needs(from, facts) {
            Some(needs) if needs.is_sym("True") => out,
            _ if self.strict => whole,
            needs => {
                self.mention_gaps(head, needs);
                out
            }
        }
    }

    // Cos[t Sqrt[-a]] has no real value for a above 0, where the answer has another form
    pub fn mention_range(&mut self, head: &str, out: &[Expr], t: Option<&Expr>) {
        let facts = self.facts.clone();
        let mut all: Vec<Expr> = vec![];
        for g in out.iter().filter_map(gaps).flatten() {
            let range = g.is("Less") || g.is("LessEqual");
            if range && !t.is_some_and(|t| g.has(t)) && !all.contains(&g) {
                all.push(g);
            }
        }
        // u <= 0 says more than u < 0
        let wider = |g: &Expr| all.contains(&raw("LessEqual", g.args().to_vec()));
        let mut all: Vec<Expr> = all
            .iter()
            .filter(|g| !g.is("Less") || !wider(g))
            .cloned()
            .collect();
        let any = join("Or", all.clone());
        let place = if any.letters().len() == 1 {
            self.place(any, &facts, 1.0).ok().flatten()
        } else {
            all.retain(|g| {
                let met = |s| Real::new(400).holds(g, &facts.sample(&g.letters(), s)?);
                (1..=16).any(|s| met(s) == Some(true))
            });
            let all: Vec<String> = all.iter().map(|g| g.to_string()).collect();
            (!all.is_empty()).then(|| format!("where {}", all.join(" or ")))
        };
        if let Some(place) = place {
            self.say(format!(
                "{head}: no real value {place}. For the form there, put it in Assuming[range, {head}[...]]."
            ));
        }
    }

    fn slope(&mut self, f: &Expr, by: &Expr) -> Result<Expr> {
        if f.is("List") {
            let mut out = vec![];
            for a in f.args() {
                out.push(self.slope(a, by)?);
            }
            return Ok(list(out));
        }
        if by.is("List") {
            let args = by.args();
            // D[f, {{x, y}}] is one slope for each letter
            if let [vars] = args
                && vars.is("List")
            {
                let mut out = vec![];
                for v in vars.args() {
                    out.push(self.slope(f, v)?);
                }
                return Ok(list(out));
            }
            ensure!(
                args.len() == 2,
                "Cannot read {by}. Use D[f, {{x, 2}}] or D[f, {{{{x, y}}}}]"
            );
            let n = args[1].whole().filter(|n| (0..=50).contains(n));
            let n = n.ok_or_else(|| anyhow!("{} is not a count", args[1]))?;
            // D[f, {{x, y}, 2}] takes all the slopes of all the slopes
            let by = if args[0].is("List") {
                list(vec![args[0].clone()])
            } else {
                args[0].clone()
            };
            let mut out = f.clone();
            for _ in 0..n {
                out = self.slope(&out, &by)?;
            }
            return Ok(out);
        }
        // A letter, or a function of one, such as x[t]
        let function = by.is("Derivative") || by.head().starts_with(char::is_lowercase);
        if !function {
            known_letter(by)?;
        }
        smooth(f, by, &self.facts)?;
        let d = self.short(&diff(f, by), &self.facts.clone());
        if let Sym(x) = by {
            match measured_slope(f, x, &d, &self.facts) {
                Some(true) => self
                    .say("D: exact rules, and it matches the measured slope to 50 digits.".into()),
                Some(false) => bail!(
                    "The slope of {} failed its own check. Do not use it",
                    clip(f)
                ),
                None => self.say("D: exact rules.".into()),
            }
        }
        Ok(d)
    }

    fn integrate(&mut self, args: &[Expr]) -> Result<Expr> {
        let mut facts = self.facts.clone();
        let (f, ranges) = (&args[0], &args[1..]);
        if f.is("List") {
            let mut out = vec![];
            for a in f.args() {
                let mut each = args.to_vec();
                each[0] = a.clone();
                out.push(self.integrate(&each)?);
            }
            return Ok(list(out));
        }
        // While a range is added up, the letters of the ranges around it stay within their own ends
        let mut around = vec![];
        for r in ranges {
            around.push(facts.clone());
            if let [x, lo, hi] = r.args() {
                known_letter(x)?;
                smooth(f, x, &facts)?;
                let turned = super::corners::order(lo, hi, &facts) == Some(1);
                let (lo, hi) = if turned { (hi, lo) } else { (lo, hi) };
                for (small, large) in [(lo, x), (x, hi)] {
                    if !small.infinite() && !large.infinite() {
                        facts.learn(&raw("Less", vec![small.clone(), large.clone()]));
                    }
                }
            }
        }
        let mut out = f.clone();
        // The last range is the inner one
        for (i, r) in ranges.iter().enumerate().rev() {
            let (area, known) = if let [x, lo, hi] = r.args() {
                let (area, known, only) = integrate::definite(&out, x, lo, hi, &around[i])
                    .map_err(|e| anyhow!("Integrate: {e}"))?;
                if let Some(c) = only {
                    let outer = |r: &Expr| r.args().first().is_some_and(|x| c.has(x));
                    ensure!(
                        !ranges[..i].iter().any(outer),
                        "Integrate: {c} does not always hold, and the area is another formula when it turns around. Split the outer range there"
                    );
                    self.say(format!(
                        "Integrate: only where {c}. For the other order, say so in Assumptions."
                    ));
                }
                (area, known)
            } else {
                known_letter(r)?;
                smooth(&out, r, &facts)?;
                integrate::indefinite(&out.join_powers(), r, &facts)
                    .ok_or_else(|| anyhow!("Integrate: no exact form found for {}", clip(&out)))?
            };
            self.note("Integrate", &known);
            out = area;
        }
        Ok(out)
    }

    fn limit(&mut self, args: &[Expr]) -> Result<Expr> {
        let facts = self.facts.clone();
        let (f, to) = (&args[0], &args[1]);
        ensure!(to.is("Rule"), "Limit needs a place, as in x -> 0");
        let (x, to) = (&to.args()[0], &to.args()[1]);
        known_letter(x)?;
        // Options leaves the direction behind the other two
        let sides = match args.get(2).map(|s| s.to_string()).as_deref() {
            Some("\"FromAbove\"" | "-1") => vec![true],
            Some("\"FromBelow\"" | "1") => vec![false],
            Some("\"TwoSided\"" | "Reals") => vec![true, false],
            Some(s) => bail!("Cannot read the direction {s}"),
            None if to.infinite() => vec![true],
            None => vec![true, false],
        };
        let mut out: Option<Expr> = None;
        let mut tried = true;
        let both = sides.len() == 2;
        let word = |up: bool| if up { "above" } else { "below" };
        for up in sides {
            if !to.infinite() && empty_side(f, x, to, up, &facts) {
                ensure!(
                    both,
                    "Limit: the formula has no real value from {}",
                    word(up)
                );
                self.say(format!(
                    "Limit: from {} only. On the other side the formula has no real value.",
                    word(!up)
                ));
                continue;
            }
            let v = limit(&f.join_powers(), x, to, up, &facts).ok_or_else(|| {
                let more = if f.letters().len() > 1 {
                    ". If it depends on the letters, say which values they can have in Assumptions"
                } else {
                    ""
                };
                anyhow!("Limit: none found for {}{more}", clip(f))
            })?;
            let v = self.short(&v, &facts);
            match near_limit(f, x, to, up, &v, &facts) {
                Some(good) => ensure!(
                    good,
                    "Limit: the result failed its own check, so it was dropped"
                ),
                None => tried = false,
            }
            if let Some(old) = &out
                && !matches!(
                    is_zero_expr(&(old - &v), &facts),
                    Verdict::Proven | Verdict::Likely(_)
                )
                && *old != v
            {
                self.say(format!("Limit: from above it is {old}, from below {v}."));
                return Ok(sym("Indeterminate"));
            }
            out = Some(v);
        }
        self.say(if tried {
            "Limit: worked out exactly, and values close by head for it.".into()
        } else {
            "Limit: worked out exactly. Values close by could not be tried.".into()
        });
        out.ok_or_else(|| anyhow!("Limit: the formula has no real value near there"))
    }

    fn series(&mut self, args: &[Expr]) -> Result<Expr> {
        let facts = self.facts.clone();
        let f = &args[0];
        let [x, at, n] = items(&args[1], "Series")? else {
            bail!("Series needs {{x, place, count}}")
        };
        let n = n.whole().filter(|n| (0..=60).contains(n));
        let n = n.ok_or_else(|| anyhow!("Series needs a whole count"))?;
        smooth(f, x, &facts)?;
        let h = sym("h$");
        let moved = f.swap(x, &(at + &h));
        let near = facts.with(&raw("Less", vec![int(0), h.clone()]));
        // Some terms may cancel, so it can take more than asked for
        let counts = [2, 5, 9, 18].map(|more| n as usize + more);
        let s = series(&moved, &h, &counts, &near, &|s| {
            s.low + s.c.len() as i64 > n
        })
        .ok_or_else(|| anyhow!("Series: none found for {}", clip(f)))?;
        let mut out = vec![];
        for (k, c) in s.c.iter().enumerate() {
            let k = s.low + k as i64;
            if k > n {
                break;
            }
            ensure!(
                !c.has(&h),
                "This has a log at that place, which is not covered"
            );
            out.push(self.short(c, &facts) * pow(x - at, int(k)));
        }
        let out = add(out);
        // The part left over must shrink like the next power
        let gap = f - &out;
        let Sym(name) = x else {
            bail!("{x} is not a letter")
        };
        let mut checked = false;
        // Close enough for formulas that change over 10^-30 as well
        let steps = [160, 200];
        for seed in 1..=3 {
            let mut letters = gap.letters();
            letters.extend(at.letters());
            letters.remove(name);
            let Some(mut p) = facts.sample(&letters, seed) else {
                break;
            };
            let mut real = Real::new(800 + 200 * (n as usize + 2) * 2);
            let Some(base) = real.value(at, &p) else {
                continue;
            };
            for up in [true, false] {
                let mut left = vec![];
                for k in steps {
                    let step = real.whole_power(&real.int(2), -k).unwrap();
                    p.insert(name.clone(), if up { &base + step } else { &base - step });
                    let allowed = facts.condition();
                    if allowed.iter().any(|c| real.holds(c, &p) == Some(false)) {
                        break;
                    }
                    let Some(v) = real.value(&gap, &p) else {
                        break;
                    };
                    let noise = super::simplify::parts(&gap, &p, &mut real) - real.bits as isize;
                    left.push((size(&v), size(&v) < noise + 100));
                }
                let [(far, _), (near, none)] = left[..] else {
                    continue;
                };
                // A step 2^40 times shorter leaves 2^40 times less for each power
                let fits = none || far - near > 40 * (n as isize + 1) - 8;
                ensure!(
                    fits || !up,
                    "Series: the result failed its own check, so it was dropped"
                );
                ensure!(
                    fits,
                    "Series: from above it is {out}, but from below the formula is different there. Split it, or give the side with Assumptions -> {x} > {at}"
                );
                checked = true;
            }
        }
        self.say(format!(
            "Series: exact up to power {n}. {}",
            if checked {
                "The part left out shrinks as it should."
            } else {
                "It could not be tried out with numbers."
            }
        ));
        Ok(out)
    }

    // Names next to their values, as {x -> 1, y -> 2}
    pub fn as_rules(names: &[Expr], values: Vec<Expr>) -> Expr {
        list(
            names
                .iter()
                .zip(values)
                .map(|(n, v)| raw("Rule", vec![n.clone(), v]))
                .collect(),
        )
    }

    fn solve(&mut self, args: &[Expr]) -> Result<Expr> {
        domain(args.get(2))?;
        let mut facts = self.facts.clone();
        let vars = letter_list(&args[1]);
        let mut parts = vec![];
        flat_and(&args[0], &mut parts);
        let (mut equations, mut limits) = (vec![], vec![]);
        for p in parts {
            if p.is("Equal") && p.args()[0].is("List") {
                for (a, b) in p.args()[0].args().iter().zip(letter_list(&p.args()[1])) {
                    equations.push(raw("Equal", vec![a.clone(), b]));
                }
            } else if p.is("Equal") {
                equations.push(p);
            } else if p.is_sym("False") {
                return Ok(list(vec![]));
            } else if !p.is_sym("True") {
                ensure!(
                    true_or_false(&p),
                    "Solve: {} is not an equation. Write == 0 after it if you mean that",
                    clip(&p)
                );
                limits.push(p);
            }
        }
        // What is said about the other letters is given, not something to check
        let (limits, given): (Vec<Expr>, Vec<Expr>) = limits
            .into_iter()
            .partition(|l| vars.iter().any(|v| l.has(v)));
        given.iter().for_each(|g| facts.learn(g));
        let mut inside = facts.clone();
        for l in &limits {
            inside.learn(l);
        }
        let (found, rounded) = match solve::solve(&equations, &vars, &inside) {
            Ok(found) => (found, false),
            Err(why) => match self.every_root(&equations, &vars, &limits) {
                Some(found) => found,
                None => bail!("Solve: {why}"),
            },
        };
        let mut out = vec![];
        for values in found {
            let pairs: Vec<(Expr, Expr)> = vars.iter().cloned().zip(values.clone()).collect();
            let mut keep = true;
            for l in &limits {
                let l = self.run(&l.swap_all(&pairs))?;
                let l = self.simplify(&l, &facts)?;
                keep &= !l.is_sym("False");
                ensure!(
                    l.is_sym("True") || l.is_sym("False"),
                    "Whether {l} holds is not known"
                );
            }
            for e in &equations {
                // Subtracting the two sides first can cancel a zero denominator.
                if let Some(conditions) = gaps(e) {
                    for condition in conditions {
                        let miss = self.run(&condition.swap_all(&pairs))?;
                        if miss.is_sym("True") {
                            keep = false;
                            break;
                        }
                    }
                }
                if !keep {
                    break;
                }
                let gap = (&e.args()[0] - &e.args()[1]).swap_all(&pairs);
                match is_zero_expr(&gap, &facts) {
                    Verdict::Proven | Verdict::Likely(_) => {}
                    Verdict::Unsure => {
                        self.say("Solve: a solution could not be tried out with numbers.".into())
                    }
                    // Rounded roots were already closed in on by safe ranges
                    Verdict::False(_) if rounded => {}
                    Verdict::False(_) => {
                        bail!("Solve: a solution failed its own check. Do not use it")
                    }
                }
            }
            if keep {
                out.push(values);
            }
        }
        // Lowest first, when they are plain numbers
        out.sort_by(|a, b| {
            let gaps = a.iter().zip(b).map(|(p, q)| sign_of(&(p - q)).unwrap_or(0));
            gaps.map(|s| s.cmp(&0))
                .find(|o| o.is_ne())
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        self.say(
            "Solve: every solution was put back into the equations. Only real ones are listed."
                .into(),
        );
        Ok(list(
            out.into_iter().map(|v| Self::as_rules(&vars, v)).collect(),
        ))
    }

    // One equation with curves in it, and plain limits for its letter
    fn every_root(
        &mut self,
        equations: &[Expr],
        vars: &[Expr],
        limits: &[Expr],
    ) -> Option<(Vec<Vec<Expr>>, bool)> {
        let ([e], [Sym(x)]) = (equations, vars) else {
            return None;
        };
        if e.letters().len() > 1 {
            return None;
        }
        let f = &e.args()[0] - &e.args()[1];
        let mut all = limits.to_vec();
        flat_and(&super::gaps::with_needs(e)?, &mut all);
        let found = super::reduce::roots(&f, x, &all)?;
        let rounded = found.iter().any(|r| r.0.num().is_some_and(|n| !n.is_int()));
        if rounded {
            self.rounded = true;
            self.say(
                "Solve: some roots have no short exact form here, so they are given to 20 digits."
                    .into(),
            );
        }
        self.say("Solve: Proven: no root is missing.".into());
        Some((found.into_iter().map(|r| vec![r.0]).collect(), rounded))
    }

    fn find_root(&mut self, e: &Expr, start: &Expr) -> Result<Expr> {
        let mut starts = vec![];
        if start.args().first().is_some_and(|a| a.is("List")) {
            starts.extend(start.args().to_vec());
        } else {
            starts.push(start.clone());
        }
        let mut parts = vec![];
        flat_and(e, &mut parts);
        let mut zero = vec![];
        for p in parts {
            zero.push(if p.is("Equal") {
                &p.args()[0] - &p.args()[1]
            } else {
                p
            });
        }
        let mut real = Real::new(400);
        let mut at = Point::new();
        let mut names = vec![];
        for s in &starts {
            let [x, from] = s.args() else {
                bail!("Cannot read the start {s}")
            };
            let v = real
                .value(from, &Point::new())
                .ok_or_else(|| anyhow!("{from} is not a number"))?;
            at.insert(known_letter(x)?.clone(), v);
            names.push(x.clone());
        }
        // Steps can stay short for a long way, as with E^x == 2 from 300
        ensure!(
            (0..8).any(|_| settle_on(&zero, &mut at, &mut real)),
            "FindRoot: it did not settle from that start"
        );
        self.rounded = true;
        self.say("FindRoot: the equation holds to 100 digits there. Other roots may exist.".into());
        let mut out = vec![];
        for n in &names {
            let v = &at[known_letter(n)?];
            out.push(self.run(&parse::parse(&name::decimal(v, 20))?)?);
        }
        Ok(Self::as_rules(&names, out))
    }

    // DSolve and RSolve share their shape
    fn solve_rule(&mut self, head: &str, args: &[Expr]) -> Result<Expr> {
        let facts = self.facts.clone();
        let (eqs, wanted, t) = (&args[0], &args[1], &args[2]);
        let mut equations = vec![];
        flat_and(eqs, &mut equations);
        let wanted_list = letter_list(wanted);
        let mut funcs = vec![];
        for w in &wanted_list {
            funcs.push(match w {
                Call(h, a) if a.len() == 1 => Sym(h.clone()),
                w => w.clone(),
            });
        }
        let (found, known) = if head.starts_with('D') {
            solve::dsolve(&equations, &funcs, t, &facts)
        } else {
            ensure!(funcs.len() == 1, "Only one rule at a time is covered");
            solve::rsolve(&equations, &funcs[0], t, &facts).map(|r| (vec![r.0], r.1))
        }
        .map_err(|e| anyhow!("{head}: {e}"))?;
        self.note(head, &known);
        self.mention_range(head, &found, Some(t));
        let mut values = vec![];
        for (w, v) in wanted_list.iter().zip(found) {
            values.push(match w {
                Sym(_) => raw("Function", vec![t.clone(), v]),
                w => v.swap(t, &w.args()[0]),
            });
        }
        if head.ends_with("Value") {
            return Ok(if wanted.is("List") {
                list(values)
            } else {
                values.pop().unwrap()
            });
        }
        Ok(list(vec![Self::as_rules(&wanted_list, values)]))
    }

    fn least(&mut self, head: &str, args: &[Expr]) -> Result<Expr> {
        domain(args.get(2))?;
        let facts = self.facts.clone();
        let (f, when) = match args[0].args() {
            [f, rest @ ..] if args[0].is("List") => (f.clone(), raw("And", rest.to_vec())),
            _ => (args[0].clone(), truth(true)),
        };
        let vars = letter_list(&args[1]);
        let up = head.contains("Max");
        let goal = if up { -&f } else { f };
        let mut limits = one_turn(&list(vec![goal.clone(), when.clone()]), &facts);
        limits.push(when);
        let when = join("And", limits);
        let found = minimize::minimize(&goal, &when, &vars, &facts, self.seconds)
            .map_err(|e| anyhow!("{head}: {e}"))?;
        self.rounded |= found.rounded;
        if !found.sure() {
            let value = if up { -found.value } else { found.value };
            let (top, more) = if up {
                ("highest", "higher")
            } else {
                ("lowest", "lower")
            };
            bail!(
                "{head}: not settled. The {top} value found is {} with {}, but nothing rules out a {more} one. Use --seconds 60 or a smaller range",
                self.show(&value),
                self.show(&Self::as_rules(&vars, found.at))
            );
        }
        for n in found.notes {
            let n = if up {
                n.replace("lower", "higher").replace("lowest", "highest")
            } else {
                n
            };
            self.say(format!("{head}: {n}"));
        }
        let value = if up { -found.value } else { found.value };
        Ok(match head {
            "MinValue" | "MaxValue" => value,
            "ArgMin" | "ArgMax" if !args[1].is("List") => found.at[0].clone(),
            "ArgMin" | "ArgMax" => list(found.at),
            _ => list(vec![value, Self::as_rules(&vars, found.at)]),
        })
    }

    // A known function on ready inputs
    pub fn apply(&mut self, head: &str, args: Vec<Expr>) -> Result<Expr> {
        if let Some((names, body)) = self.rules.get(head).cloned() {
            ensure!(
                args.len() == names.len(),
                "{head} is set for a different count of inputs, not {}",
                args.len()
            );
            let pairs: Vec<(Expr, Expr)> = names.into_iter().map(Sym).zip(args).collect();
            return self.run(&fill(&body, &pairs));
        }
        if !SOLVERS.contains(&head) {
            count_inputs(head, args.len())?;
            let form = FORMS.contains(&head);
            if !form && !USE_ALL.contains(&head) {
                return self.work(head, args);
            }
            let from = if form {
                args[0].clone()
            } else {
                list(args.clone())
            };
            let out = self.work(head, args)?;
            let facts = self.facts.clone();
            return Ok(if form {
                self.new_form(head, &from, out, &facts)
            } else {
                self.keep_gaps(head, &from, out, &facts)
            });
        }
        let (args, facts) = self.options(head, args)?;
        let old = std::mem::replace(&mut self.facts, facts);
        let out = self.work(head, args);
        self.facts = old;
        out
    }

    fn work(&mut self, head: &str, args: Vec<Expr>) -> Result<Expr> {
        if EACH.contains(&head) {
            return self.arithmetic(head, args);
        }
        if let Some(out) = matrix::apply(self, head, &args) {
            return out;
        }
        if let Some(out) = self.quantified(head, &args) {
            return out;
        }
        if let Some(out) = algebra::apply(self, head, &args) {
            return out;
        }
        if let Some(out) = distribution::apply(self, head, &args) {
            return out;
        }
        if let Some(out) = whole::apply(self, head, &args) {
            return out;
        }
        let near = matches!(
            head,
            "Series" | "SeriesCoefficient" | "DSolve" | "DSolveValue" | "RSolve" | "RSolveValue"
        );
        let args = if near {
            args.iter().map(Expr::join_powers).collect()
        } else {
            args
        };
        match head {
            "List" | "Rule" | "Root" | "Distributed" | "Conditioned" => Ok(raw(head, args)),
            "Beta" => {
                let gamma = |e: Expr| call("Gamma", vec![e]);
                let (a, b) = (args[0].clone(), args[1].clone());
                Ok(gamma(a.clone()) * gamma(b.clone()) / gamma(a + b))
            }
            "Rescale" => {
                let ends = |e: &Expr| match e.args() {
                    [a, b] if e.is("List") => Ok((a.clone(), b.clone())),
                    _ => Err(anyhow!("Rescale needs {{low, high}}, not {e}")),
                };
                let (a, b) = ends(&args[1])?;
                let (c, d) = args.get(2).map_or(Ok((int(0), int(1))), ends)?;
                ensure!(a != b, "Rescale needs two different ends");
                let share = (&args[0] - &a) / (b - a);
                self.run(&(&c + share * (d - &c)))
            }
            "Jacobian" | "Hessian" => {
                let by = args[1].clone();
                let by = if head == "Jacobian" {
                    vec![by]
                } else {
                    vec![by, int(2)]
                };
                self.run(&raw("D", vec![args[0].clone(), list(by)]))
            }
            "PossibleZeroQ" => match is_zero_expr(&args[0], &self.facts) {
                Verdict::Proven => Ok(truth(true)),
                Verdict::False(_) => Ok(truth(false)),
                _ => bail!("Whether {} is 0 is not settled", args[0]),
            },
            "Less" | "LessEqual" | "Equal" | "Unequal" => self.compare(head, &args[0], &args[1]),
            "Greater" => self.compare("Less", &args[1], &args[0]),
            "GreaterEqual" => self.compare("LessEqual", &args[1], &args[0]),
            "And" | "Or" => {
                args.iter().try_for_each(can_hold)?;
                Ok(join(head, args))
            }
            "Alternatives" => Ok(raw(head, args)),
            "Not" => {
                can_hold(&args[0])?;
                Ok(negate(&args[0]))
            }
            "Implies" => {
                args.iter().try_for_each(can_hold)?;
                let first = negate(&args[0]);
                Ok(join("Or", vec![first, args[1].clone()]))
            }
            "SameQ" | "UnsameQ" => Ok(truth((args[0] == args[1]) == (head == "SameQ"))),
            "TrueQ" => Ok(truth(args[0].is_sym("True"))),
            "NumberQ" | "NumericQ" => Ok(truth(
                args[0].letters().is_empty() && sign_of(&args[0]).is_some(),
            )),
            "Element" => element(&args[0], &args[1]),
            "Invoke" => {
                let mut rest = args;
                let f = rest.remove(0);
                self.invoke(&f, rest)
            }
            "Map" => {
                let mut out = vec![];
                for a in items(&args[1], "Map")? {
                    out.push(self.invoke(&args[0], vec![a.clone()])?);
                }
                Ok(list(out))
            }
            "Apply" => self.invoke(&args[0], items(&args[1], "Apply")?.to_vec()),
            "Select" => {
                let mut out = vec![];
                for a in items(&args[0], "Select")? {
                    if self.invoke(&args[1], vec![a.clone()])?.is_sym("True") {
                        out.push(a.clone());
                    }
                }
                Ok(list(out))
            }
            "SortBy" | "MinimalBy" | "MaximalBy" => self.sort_by(head, &args),
            "Fold" => {
                let (mut v, all) = if args.len() > 2 {
                    (args[1].clone(), items(&args[2], head)?)
                } else {
                    let all = items(&args[1], head)?;
                    ensure!(!all.is_empty(), "The list is empty");
                    (all[0].clone(), &all[1..])
                };
                for a in all {
                    v = self.invoke(&args[0], vec![v, a.clone()])?;
                }
                Ok(v)
            }
            "Nest" => {
                let mut v = args[1].clone();
                for _ in 0..whole(&args[2], head)? {
                    v = self.invoke(&args[0], vec![v])?;
                }
                Ok(v)
            }
            "ReplaceRepeated" => {
                let mut e = args[0].clone();
                for _ in 0..1000 {
                    let next = self.apply("ReplaceAll", vec![e.clone(), args[1].clone()])?;
                    if next == e {
                        return Ok(e);
                    }
                    e = next;
                }
                bail!("//. kept changing the formula")
            }
            "ReplaceAll" => {
                let sets = args[1].args();
                if args[1].is("List") && sets.first().is_some_and(|s| s.is("List")) {
                    let mut out = vec![];
                    for s in sets {
                        out.push(self.apply("ReplaceAll", vec![args[0].clone(), s.clone()])?);
                    }
                    return Ok(list(out));
                }
                let mut pairs = vec![];
                for r in letter_list(&args[1]) {
                    ensure!(r.is("Rule"), "{r} is not a rule. Use x -> 1");
                    if r.has_head(&["Pattern"]) {
                        return Err(uncovered("A rule with a pattern"));
                    }
                    for from in choices(&r.args()[0]) {
                        pairs.push((from.clone(), r.args()[1].clone()));
                    }
                }
                self.run(&fill(&args[0], &pairs))
            }
            "Part" => self.part(&args[0], &args[1..]),
            "D" => {
                let mut out = args[0].clone();
                for by in &args[1..] {
                    out = self.slope(&out, by)?;
                }
                Ok(out)
            }
            "Derivative" => {
                // f'[x] for a function that is written out, or an unknown one that DSolve will read
                let mut x = sym("x$");
                let body = match &args[1] {
                    Sym(f) => match self.rules.get(f).cloned() {
                        Some((names, body)) if names.len() == 1 => {
                            x = Sym(names[0].clone());
                            body
                        }
                        Some(_) => return Err(uncovered("This derivative")),
                        None if EACH.contains(&&**f) => raw(f, vec![x.clone()]),
                        None => return Ok(raw(head, args)),
                    },
                    f if f.is("Function") => raw("Invoke", vec![f.clone(), x.clone()]),
                    _ => return Err(uncovered("This derivative")),
                };
                let [times, _, at] = &args[..] else {
                    return Err(uncovered("This derivative"));
                };
                let mut d = self.run(&body)?;
                for _ in 0..whole(times, head)? {
                    d = self.slope(&d, &x)?;
                }
                self.run(&fill(&d, &[(x, at.clone())]))
            }
            "Integrate" => self.integrate(&args),
            "NIntegrate" => {
                let [x, lo, hi] = items(&args[1], head)? else {
                    bail!("NIntegrate needs {{x, from, to}}")
                };
                smooth(&args[0], x, &self.facts)?;
                let v = integrate::area_at(&args[0], x, lo, hi, &Point::new())
                    .ok_or_else(|| anyhow!("NIntegrate: the area does not settle"))?;
                self.rounded = true;
                self.say("NIntegrate: two step sizes agree to 55 digits.".into());
                self.run(&parse::parse(&name::decimal(&v, 20))?)
            }
            "Limit" => self.limit(&args),
            "Series" => self.series(&args),
            "Normal" | "MatrixForm" | "Chop" | "Evaluate" | "Identity" => Ok(args[0].clone()),
            "SeriesCoefficient" => {
                let s = self.series(&args)?;
                let [x, at, n] = items(&args[1], head)? else {
                    bail!("SeriesCoefficient needs {{x, place, power}}")
                };
                let c = poly_in(&s.swap(x, &(x + at)), x)
                    .ok_or_else(|| anyhow!("No such coefficient"))?;
                Ok(c.get(whole(n, head)?).cloned().unwrap_or(int(0)))
            }
            "Simplify" | "FullSimplify" | "Refine" => {
                let mut facts = self.facts.clone();
                for a in &args[1..] {
                    facts.learn(a);
                }
                self.simplify(&args[0], &facts)
            }
            // Rebuilt first, so that (1 + x)^2/(1 + x) meets before anything opens
            "Expand" | "ExpandAll" => Ok(on_each(&args[0], &mut |e| {
                expand(&e.swap_with(&mut |_| None))
            })),
            "Together" | "Cancel" => {
                let facts = self.facts.clone();
                Ok(on_each(&args[0], &mut |e| tidy(e, &facts)))
            }
            "Factor" => {
                let facts = self.facts.clone();
                Ok(on_each(&args[0], &mut |e| {
                    let desk = super::simplify::Desk::new(&[e], &facts);
                    desk.read(e)
                        .map_or(e.clone(), |f| desk.write_frac(&f, true))
                }))
            }
            "Coefficient" => {
                let k = args.get(2).map_or(Ok(1), |k| whole(k, head))?;
                let of = args[1].factors();
                ensure!(
                    k > 0 || of.len() == 1,
                    "Ask for the part without {} one letter at a time",
                    args[1]
                );
                // x^2 y asks for x^2 first and then for y
                let mut out = args[0].clone();
                for f in of {
                    let (x, n) = f.base_power();
                    ensure!(
                        x.num().is_none(),
                        "{} is not a letter. It may already have a value",
                        args[1]
                    );
                    let c = poly_in(&out, &x).ok_or_else(|| anyhow!("Not a polynomial in {x}"))?;
                    out = c.get(whole(&n, head)? * k).cloned().unwrap_or(int(0));
                }
                Ok(out)
            }
            "CoefficientList" if args[1].is("List") => {
                Err(uncovered("CoefficientList in several letters"))
            }
            "CoefficientList" => poly_in(&args[0], &args[1])
                .map(list)
                .ok_or_else(|| anyhow!("Not a polynomial in {}", args[1])),
            "N" => {
                let digits = args
                    .get(1)
                    .map_or(Some(17), |d| d.whole())
                    .filter(|d| (1..=300).contains(d));
                let digits =
                    digits.ok_or_else(|| anyhow!("N needs a count of digits from 1 to 300"))?;
                self.numeric(&args[0], digits as usize)
            }
            "Rationalize" => {
                // Whoever asks for a fraction wants to see one
                let decimals = std::mem::replace(&mut self.decimals, false);
                let Some(within) = args.get(1) else {
                    return Ok(args[0].clone());
                };
                // Wolfram leaves an exact fraction alone. Only a decimal in the text can mean a rounded one
                if args[0].num().is_some() && !decimals || within.is_zero() {
                    return Ok(args[0].clone());
                }
                let exact = |e: &Expr| match e {
                    Num(n) => Some(n.clone()),
                    e => settled(e, &Point::new(), 60)
                        .and_then(|v| dashu::rational::RBig::try_from(v).ok()),
                };
                let (Some(x), Some(by)) = (exact(&args[0]), exact(within)) else {
                    return Err(uncovered("Rationalize without plain numbers"));
                };
                ensure!(
                    !super::expr::negative(&by),
                    "Rationalize needs a gap above 0"
                );
                self.say("Rationalize: the smallest denominator within that gap.".into());
                Ok(Num(dashu::rational::RBig::simplest_in(&x - &by, x + by)))
            }
            "Solve" => self.solve(&args),
            "NSolve" => {
                let found = self.solve(&args)?;
                self.numeric(&found, 17)
            }
            "FindRoot" => self.find_root(&args[0], &args[1]),
            "DSolve" | "DSolveValue" | "RSolve" | "RSolveValue" => self.solve_rule(head, &args),
            "Minimize" | "Maximize" | "MinValue" | "MaxValue" | "ArgMin" | "ArgMax" => {
                self.least(head, &args)
            }
            "NMinimize" | "NMaximize" | "NMinValue" | "NMaxValue" | "NArgMin" | "NArgMax" => {
                let found = self.least(&head[1..], &args)?;
                // Without a lowest value there is nothing to round
                if found.has(&sym("Indeterminate")) {
                    return Ok(found);
                }
                self.numeric(&found, 17)
            }
            "FindMinimum" | "FindMaximum" | "FindMinValue" | "FindMaxValue" | "FindArgMin"
            | "FindArgMax" => bail!(
                "{head} stops at the first dip or peak near its start. Use NMinimize or NMaximize, which find the best value in the whole range"
            ),
            "LinearOptimization" => {
                let goal = list(vec![args[0].clone(), args[1].clone()]);
                let found = self.least("Minimize", &[goal, args[2].clone()])?;
                Ok(found.args()[1].clone())
            }
            "NLimit" => {
                let found = self.limit(&args)?;
                self.numeric(&found, 17)
            }
            "Max" | "Min" => {
                let out = call(head, args);
                if !out.is(head) || !out.letters().is_empty() {
                    return Ok(out);
                }
                let mut best = out.args()[0].clone();
                for a in &out.args()[1..] {
                    match sign_of(&(a - &best)) {
                        Some(s) if (s > 0) == (head == "Max") && s != 0 => best = a.clone(),
                        Some(_) => {}
                        None => return Ok(out),
                    }
                }
                Ok(best)
            }
            "Clip" if args[0].is("List") => {
                let mut out = vec![];
                for a in args[0].args() {
                    let mut each = args.clone();
                    each[0] = a.clone();
                    out.push(self.apply(head, each)?);
                }
                Ok(list(out))
            }
            "Clip" => {
                let (lo, hi) = match args.get(1) {
                    Some(r) if r.args().len() == 2 => (r.args()[0].clone(), r.args()[1].clone()),
                    None => (int(-1), int(1)),
                    _ => bail!("Clip needs {{low, high}}"),
                };
                // Languages disagree about limits that are the wrong way round
                let room = &hi - &lo;
                let sign = if room.letters().is_empty() {
                    let s = sign_of(&room)
                        .or_else(|| reduce::exact_sign(&room))
                        .ok_or_else(|| {
                            anyhow!("The order of the limits {lo} and {hi} is not settled")
                        })?;
                    (s as i8, s as i8)
                } else {
                    self.facts.sign(&simplify(&room, &self.facts))
                };
                ensure!(
                    sign.1 >= 0,
                    "The limits of this clamp are the wrong way round: {lo} is above {hi}"
                );
                if sign.0 < 0 {
                    self.say(format!("{head}: this takes {lo} to be at or below {hi}."));
                }
                let top = self.apply("Min", vec![hi, args[0].clone()])?;
                self.apply("Max", vec![lo, top])
            }
            // Sin[x]/x has no value at 0, and Sinc is 1 there
            "Sinc" if !args[0].letters().is_empty() => Err(uncovered("Sinc of a letter")),
            "Sinc" if args[0].is_zero() => Ok(int(1)),
            "Sinc" => Ok(call("Sin", vec![args[0].clone()]) / &args[0]),
            "Quotient" => Ok(call("Floor", vec![&args[0] / &args[1]])),
            "Boole" => match &args[0] {
                e if e.is_sym("True") => Ok(int(1)),
                e if e.is_sym("False") => Ok(int(0)),
                e if e.is("List") => {
                    let mut out = vec![];
                    for a in e.args() {
                        out.push(self.apply(head, vec![a.clone()])?);
                    }
                    Ok(list(out))
                }
                e => {
                    can_hold(e)?;
                    Ok(raw(
                        "Piecewise",
                        vec![list(vec![list(vec![int(1), e.clone()])]), int(0)],
                    ))
                }
            },
            "Piecewise" => {
                let mut left = vec![];
                let mut last = args.get(1).cloned().unwrap_or(int(0));
                for c in items(&args[0], head)? {
                    let [value, when] = items(c, head)? else {
                        bail!("Piecewise needs {{value, condition}} pairs")
                    };
                    can_hold(when)?;
                    if when.is_sym("False") {
                        continue;
                    }
                    if when.is_sym("True") {
                        last = value.clone();
                        break;
                    }
                    left.push(c.clone());
                }
                Ok(if left.is_empty() {
                    last
                } else {
                    raw(head, vec![list(left), last])
                })
            }
            "Quantity" if args.len() == 1 => units::quantity(int(1), args[0].clone()),
            "Quantity" => units::quantity(args[0].clone(), args[1].clone()),
            "UnitConvert" => {
                self.say("UnitConvert: exact factors from the definitions of the units.".into());
                units::convert(&args[0], &args[1])
            }
            "QuantityMagnitude" => Ok(match args.get(1) {
                Some(u) => units::magnitude(&units::convert(&args[0], u)?),
                None => units::magnitude(&args[0]),
            }),
            "QuantityUnit" => Ok(units::unit(&args[0])),
            // 0.5 and 1/2 are the same here, and a > b is kept as b < a
            "Head" => match &args[0] {
                Num(n) if !n.is_int() => Err(uncovered("The Head of a fraction")),
                e if e.is("Less") || e.is("LessEqual") => {
                    Err(uncovered("The Head of a comparison"))
                }
                e => Ok(sym(e.head())),
            },
            "LeafCount" => {
                self.say("LeafCount: a size to compare forms with. Wolfram's own count can differ a little.".into());
                Ok(int(args[0].size() as i64))
            }
            "FreeQ" => {
                if args[1].has_head(&["Pattern"]) {
                    return Err(uncovered("FreeQ with a pattern"));
                }
                let found =
                    |e: &Expr| args[0].has(e) || matches!(e, Sym(s) if args[0].has_head(&[s]));
                Ok(truth(!choices(&args[1]).iter().any(found)))
            }
            "Rust" => {
                let text = rust::write(self, &args)?;
                self.say("Rust: the test holds the code to 40-digit values. Run it before you trust the code.".into());
                Ok(Str(text.as_str().into()))
            }
            "Samples" => rust::samples(self, &args),
            "Range" | "ConstantArray" | "MapThread" | "First" | "Last" | "Rest" | "Most"
            | "Take" | "Drop" | "Length" | "Total" | "Sort" | "Reverse" | "Join" | "Append"
            | "Prepend" | "Flatten" | "Union" | "DeleteDuplicates" | "Tuples" | "Subsets"
            | "Permutations" | "Mean" | "Median" | "Variance" | "StandardDeviation"
            | "RootMeanSquare" | "GeometricMean" | "HarmonicMean" | "Covariance"
            | "Correlation" | "Accumulate" | "Differences" | "Partition" => {
                self.list_work(head, args)
            }
            // A letter used as a function, such as x[t], waits for DSolve or RSolve
            _ if head.starts_with(|c: char| c.is_lowercase()) => Ok(raw(head, args)),
            _ => Err(uncovered(head)),
        }
    }

    // Ties stay in the order of the list, except that SortBy also puts those in order
    fn sort_by(&mut self, head: &str, args: &[Expr]) -> Result<Expr> {
        let mut all = vec![];
        for a in items(&args[0], head)? {
            all.push((self.invoke(&args[1], vec![a.clone()])?, a.clone()));
        }
        match head {
            "SortBy" => all.sort_by(|a, b| in_order(&a.0, &b.0).then_with(|| in_order(&a.1, &b.1))),
            "MinimalBy" => all.sort_by(|a, b| in_order(&a.0, &b.0)),
            _ => all.sort_by(|a, b| in_order(&b.0, &a.0)),
        }
        if let Some(n) = args.get(2) {
            let n = whole(n, head)?;
            ensure!(n <= all.len(), "The list has only {} entries", all.len());
            all.truncate(n);
        } else if head != "SortBy" {
            let ties = all
                .iter()
                .take_while(|a| in_order(&a.0, &all[0].0).is_eq())
                .count();
            all.truncate(ties);
        }
        Ok(list(all.into_iter().map(|a| a.1).collect()))
    }

    // Sort with a test of your own. When neither may come first, the later one does, as in Wolfram
    fn sort_with(&mut self, all: &[Expr], test: &Expr) -> Result<Vec<Expr>> {
        if all.len() < 2 {
            return Ok(all.to_vec());
        }
        let (a, b) = all.split_at(all.len() / 2);
        let (a, b) = (self.sort_with(a, test)?, self.sort_with(b, test)?);
        let (mut out, mut i, mut j) = (vec![], 0, 0);
        while i < a.len() && j < b.len() {
            let first = self.invoke(test, vec![a[i].clone(), b[j].clone()])?;
            ensure!(
                first.is_sym("True") || first.is_sym("False"),
                "Whether {first} holds is not known"
            );
            if first.is_sym("True") {
                out.push(a[i].clone());
                i += 1;
            } else {
                out.push(b[j].clone());
                j += 1;
            }
        }
        out.extend_from_slice(&a[i..]);
        out.extend_from_slice(&b[j..]);
        Ok(out)
    }

    fn part(&mut self, e: &Expr, at: &[Expr]) -> Result<Expr> {
        let Some((first, rest)) = at.split_first() else {
            return Ok(e.clone());
        };
        // Sums and the like are kept in an order of our own, so their parts mean nothing
        let all = match e.head() {
            "List" | "Rule" | "Equal" => e.args(),
            _ => return Err(uncovered(&format!("Part of {}", clip(e)))),
        };
        if first.is_sym("All") {
            let mut out = vec![];
            for a in all {
                out.push(self.part(a, rest)?);
            }
            return Ok(list(out));
        }
        if first.is("List") {
            let mut out = vec![];
            for i in first.args() {
                let mut next = vec![i.clone()];
                next.extend(rest.to_vec());
                out.push(self.part(e, &next)?);
            }
            return Ok(list(out));
        }
        let i = first
            .whole()
            .ok_or_else(|| anyhow!("{first} is not a position"))?;
        if i == 0 {
            return Ok(sym(e.head()));
        }
        let at = if i < 0 { all.len() as i64 + i } else { i - 1 };
        let part = usize::try_from(at).ok().and_then(|i| all.get(i));
        self.part(
            part.ok_or_else(|| anyhow!("There is no part {i} of {}", clip(e)))?,
            rest,
        )
    }

    fn list_work(&mut self, head: &str, args: Vec<Expr>) -> Result<Expr> {
        match head {
            "Range" => {
                return Ok(list(match &args[..] {
                    [n] => count_up(&int(1), n, &int(1))?,
                    [a, b] => count_up(a, b, &int(1))?,
                    [a, b, s, ..] => count_up(a, b, s)?,
                    _ => bail!("Range needs an end"),
                }));
            }
            "ConstantArray" => {
                let mut out = args[0].clone();
                for n in letter_list(&args[1]).iter().rev() {
                    out = list(vec![out; whole(n, head)?]);
                }
                return Ok(out);
            }
            "MapThread" => {
                let rows = items(&args[1], head)?;
                let n = rows.first().map_or(0, |r| r.args().len());
                let mut out = vec![];
                for i in 0..n {
                    let mut each = vec![];
                    for r in rows {
                        ensure!(items(r, head)?.len() == n, "The lists differ in length");
                        each.push(r.args()[i].clone());
                    }
                    out.push(self.invoke(&args[0], each)?);
                }
                return Ok(list(out));
            }
            "Median" | "Variance" | "StandardDeviation"
                if args[0].args().iter().any(|a| a.is("List")) =>
            {
                // One answer for each column
                let columns = self.work("Transpose", args)?;
                let mut out = vec![];
                for c in columns.args() {
                    out.push(self.list_work(head, vec![c.clone()])?);
                }
                return Ok(list(out));
            }
            _ => {}
        }
        // A rule and an equation have two clear ends. Sums and the like are kept in an order of our own
        let ends = matches!(head, "First" | "Last") && (args[0].is("Rule") || args[0].is("Equal"));
        let all = if ends {
            args[0].args()
        } else {
            items(&args[0], head)?
        }
        .to_vec();
        if matches!(
            head,
            "First"
                | "Last"
                | "Rest"
                | "Most"
                | "Mean"
                | "Median"
                | "RootMeanSquare"
                | "GeometricMean"
                | "HarmonicMean"
        ) {
            ensure!(!all.is_empty(), "{head} of an empty list");
        }
        Ok(match head {
            "First" => all[0].clone(),
            "Last" => all[all.len() - 1].clone(),
            "Rest" => list(all[1..].to_vec()),
            "Most" => list(all[..all.len() - 1].to_vec()),
            "Take" | "Drop" => {
                let n = all.len();
                let (a, b) = stretch(&args[1], n)
                    .ok_or_else(|| anyhow!("{head} cannot read {} on a list of {n}", args[1]))?;
                list(if head == "Take" {
                    all[a..b].to_vec()
                } else {
                    [&all[..a], &all[b..]].concat()
                })
            }
            "Length" => int(all.len() as i64),
            "Total" => self.apply("Plus", all)?,
            "Sort" => {
                if let Some(test) = args.get(1) {
                    return Ok(list(self.sort_with(&all, test)?));
                }
                if all
                    .iter()
                    .any(|a| a.num().is_none() && a.letters().is_empty() && sign_of(a).is_some())
                {
                    self.say("Sort: by value. Wolfram puts exact roots such as Sqrt[2] after plain numbers.".into());
                }
                let mut out = all;
                out.sort_by(in_order);
                list(out)
            }
            "Reverse" => list(all.into_iter().rev().collect()),
            "Join" => {
                let mut out = vec![];
                for a in &args {
                    out.extend(items(a, head)?.to_vec());
                }
                list(out)
            }
            "Append" | "Prepend" => {
                let mut out = all;
                out.insert(
                    if head == "Append" { out.len() } else { 0 },
                    args[1].clone(),
                );
                list(out)
            }
            "Flatten" => {
                let depth = args.get(1).map_or(Ok(usize::MAX), |d| whole(d, head))?;
                let mut out = vec![];
                flatten(&args[0], depth, &mut out);
                list(out)
            }
            "Union" | "DeleteDuplicates" => {
                let mut out: Vec<Expr> = vec![];
                for a in &args {
                    for x in items(a, head)? {
                        if !out.contains(x) {
                            out.push(x.clone());
                        }
                    }
                }
                if head == "Union" {
                    out.sort_by(in_order);
                }
                list(out)
            }
            "Tuples" => {
                let mut sets: Vec<Vec<Expr>> = vec![];
                match args.get(1) {
                    Some(n) => sets.resize(whole(n, head)?, all),
                    None => {
                        for s in &all {
                            sets.push(items(s, head)?.to_vec());
                        }
                    }
                }
                let size: f64 = sets.iter().map(|s| s.len() as f64).product();
                ensure!(
                    size <= 2e6,
                    "{size} tuples are too many to list. Dice such as Chance[4d6kh3 >= 15] are counted without a list"
                );
                let mut out = vec![vec![]];
                for s in sets {
                    let mut next = Vec::with_capacity(out.len() * s.len());
                    for left in &out {
                        for x in &s {
                            let mut t: Vec<Expr> = left.clone();
                            t.push(x.clone());
                            next.push(t);
                        }
                    }
                    out = next;
                }
                list(out.into_iter().map(list).collect())
            }
            "Subsets" => {
                ensure!(all.len() <= 20, "Too many subsets");
                // 2 means up to two, {2} exactly two, and {1, 2} one or two
                let (few, many) = match args.get(1) {
                    None => (0, all.len()),
                    Some(n) => match n.args() {
                        [] => (0, whole(n, head)?),
                        [n] => (whole(n, head)?, whole(n, head)?),
                        [a, b] => (whole(a, head)?, whole(b, head)?),
                        _ => return Err(uncovered("Subsets with a step")),
                    },
                };
                let mut picks: Vec<Vec<usize>> = vec![];
                for bits in 0..1u32 << all.len() {
                    if (few..=many).contains(&(bits.count_ones() as usize)) {
                        picks.push((0..all.len()).filter(|i| bits >> i & 1 == 1).collect());
                    }
                }
                picks.sort_by(|a, b| a.len().cmp(&b.len()).then_with(|| a.cmp(b)));
                list(
                    picks
                        .iter()
                        .map(|p| list(p.iter().map(|i| all[*i].clone()).collect()))
                        .collect(),
                )
            }
            "Permutations" => {
                ensure!(all.len() <= 9, "Too many orders");
                let mut out = vec![vec![]];
                for _ in 0..all.len() {
                    let mut next = vec![];
                    for left in &out {
                        for i in 0..all.len() {
                            if !left.contains(&i) {
                                let mut p: Vec<usize> = left.clone();
                                p.push(i);
                                next.push(p);
                            }
                        }
                    }
                    out = next;
                }
                let mut seen = vec![];
                for p in out {
                    let row = list(p.iter().map(|i| all[*i].clone()).collect());
                    if !seen.contains(&row) {
                        seen.push(row);
                    }
                }
                list(seen)
            }
            "Mean" => {
                let n = int(all.len() as i64);
                let total = self.apply("Plus", all)?;
                self.apply("Times", vec![total, int(1) / n])?
            }
            "RootMeanSquare" | "GeometricMean" | "HarmonicMean" => {
                let share = super::expr::ratio(1, all.len() as i64);
                let each = |k: i64| all.iter().map(|a| pow(a.clone(), int(k))).collect();
                match head {
                    "RootMeanSquare" => super::expr::sqrt(share * super::expr::add(each(2))),
                    "HarmonicMean" if all.iter().any(|a| a.is_zero()) => int(0),
                    "HarmonicMean" => int(1) / (share * super::expr::add(each(-1))),
                    _ => pow(super::expr::mul(all), share),
                }
            }
            "Covariance" | "Correlation" => {
                let more = items(&args[1], head)?;
                ensure!(all.len() == more.len(), "The lists differ in length");
                ensure!(all.len() > 1, "{head} needs two values or more");
                let share = super::expr::ratio(1, all.len() as i64);
                let gaps = |v: &[Expr]| -> Vec<Expr> {
                    let mean = &share * super::expr::add(v.to_vec());
                    v.iter().map(|a| a - &mean).collect()
                };
                let (a, b) = (gaps(&all), gaps(more));
                let dot = |a: &[Expr], b: &[Expr]| {
                    super::expr::add(a.iter().zip(b).map(|(x, y)| x * y).collect())
                };
                let facts = self.facts.clone();
                if head == "Covariance" {
                    let v = dot(&a, &b) / int(all.len() as i64 - 1);
                    return Ok(self.short(&v, &facts));
                }
                let size = super::expr::sqrt(dot(&a, &a) * dot(&b, &b));
                ensure!(
                    !size.is_zero(),
                    "A list whose values are all the same has no correlation"
                );
                self.short(&(dot(&a, &b) / size), &facts)
            }
            "Median" => {
                let mut s = all;
                s.sort_by(in_order);
                (&s[(s.len() - 1) / 2] + &s[s.len() / 2]) / int(2)
            }
            "Variance" | "StandardDeviation" => {
                ensure!(all.len() > 1, "{head} needs two values or more");
                let n = all.len() as i64;
                let mean = self.apply("Mean", vec![list(all.clone())])?;
                let less = self.apply("Times", vec![int(-1), mean])?;
                let mut gaps = vec![];
                for a in all {
                    let gap = self.apply("Plus", vec![a, less.clone()])?;
                    gaps.push(self.apply("Power", vec![gap, int(2)])?);
                }
                let sum = self.apply("Plus", gaps)?;
                let v = self.apply("Times", vec![sum, super::expr::ratio(1, n - 1)])?;
                if head == "Variance" {
                    v
                } else {
                    self.apply("Sqrt", vec![v])?
                }
            }
            "Accumulate" => {
                let mut out: Vec<Expr> = vec![];
                for a in all {
                    out.push(match out.last() {
                        Some(last) => self.apply("Plus", vec![last.clone(), a])?,
                        None => a,
                    });
                }
                list(out)
            }
            "Differences" => {
                let mut out = all;
                for _ in 0..args.get(1).map_or(Ok(1), |n| whole(n, head))? {
                    let mut gaps = vec![];
                    for w in out.windows(2) {
                        let less = self.apply("Times", vec![int(-1), w[0].clone()])?;
                        gaps.push(self.apply("Plus", vec![w[1].clone(), less])?);
                    }
                    out = gaps;
                }
                list(out)
            }
            _ => {
                let n = whole(&args[1], head)?;
                let step = args.get(2).map_or(Ok(n), |s| whole(s, head))?;
                ensure!(n > 0 && step > 0, "{head} needs counts above 0");
                list(
                    all.windows(n)
                        .step_by(step)
                        .map(|w| list(w.to_vec()))
                        .collect(),
                )
            }
        })
    }

    pub fn show(&self, e: &Expr) -> String {
        if let Str(s) = e {
            return s.to_string();
        }
        let shown = super::gaps::preserve(e.clone(), gather_logs(e));
        self.with_decimals(&shown).to_string()
    }

    fn with_decimals(&self, e: &Expr) -> Expr {
        match e {
            Num(n) => match as_decimal(n, self.decimals, self.rounded) {
                // The minus stays in front, where a sum or product can show it
                Some(text) => match text.strip_prefix('-') {
                    Some(size) => raw("Times", vec![int(-1), sym(size)]),
                    None => sym(&text),
                },
                None => e.clone(),
            },
            // Sqrt[x] must not turn into x^0.5
            Call(h, args) if &**h == "Power" && args[1].num().is_some() => Call(
                h.clone(),
                vec![self.with_decimals(&args[0]), args[1].clone()],
            ),
            Call(h, args) => {
                let mut out = vec![];
                for a in args {
                    let new = self.with_decimals(a);
                    if &**h == "Times" && new.is("Times") && !a.is("Times") {
                        out.extend(new.args().to_vec());
                    } else {
                        out.push(new);
                    }
                }
                Call(h.clone(), out)
            }
            _ => e.clone(),
        }
    }
}

// 5/4 as 1.25 when the question has decimals. 1/3 stays a fraction. A long one from a rounded number is rounded
fn as_decimal(n: &dashu::rational::RBig, decimals: bool, rounded: bool) -> Option<String> {
    if n.is_int() {
        // A rounded number of this size ends in zeros
        let text = n.numerator().to_string();
        let digits = text.trim_start_matches('-').trim_end_matches('0').len();
        if !rounded || text.len() < 25 || digits > 20 {
            return None;
        }
        return Some(short_power(
            &settled(&Num(n.clone()), &Point::new(), 30)?,
            digits,
        ));
    }
    let mut bottom = n.denominator().clone();
    // An exact decimal needs as many places as the bottom has factors of 2 or 5, whichever is more
    let mut places = 0;
    for p in [2u8, 5] {
        let mut count = 0;
        while (&bottom % p) == 0 {
            bottom /= p;
            count += 1;
        }
        places = places.max(count);
    }
    let long = n.denominator().to_string().len() > 7;
    let ends = bottom.is_one();
    if !(ends && decimals || long && rounded) {
        return None;
    }
    let digits = if ends {
        let ten = dashu::integer::UBig::from(10u8).pow(places);
        let all = n * dashu::rational::RBig::from(ten);
        all.numerator().to_string().trim_start_matches('-').len()
    } else {
        17
    };
    if digits > 300 {
        return None;
    }
    Some(short_power(
        &settled(&Num(n.clone()), &Point::new(), digits + 10)?,
        digits,
    ))
}

// A number in a note. One that is too large or small for an f64 keeps its power of ten
fn brief(v: &Big) -> String {
    let x = plain(v);
    if x.is_finite() && (x != 0.0 || is_zero(v)) {
        short(x)
    } else {
        short_power(v, 6)
    }
}

// 1.5*^-30 for a number with many zeros
fn short_power(v: &super::real::Big, digits: usize) -> String {
    let text = name::decimal(v, digits);
    match text.split_once("*10^") {
        Some((front, power)) => format!(
            "{}*^{power}",
            front.trim_end_matches('0').trim_end_matches('.')
        ),
        None => text,
    }
}

// Long formulas are cut in messages
pub fn clip(e: &Expr) -> String {
    let text = e.to_string();
    if text.chars().count() > 160 {
        text.chars().take(157).collect::<String>() + "..."
    } else {
        text
    }
}

fn count_up(from: &Expr, to: &Expr, step: &Expr) -> Result<Vec<Expr>> {
    let (Num(a), Num(b), Num(s)) = (from, to, step) else {
        bail!("The range from {from} to {to} needs plain numbers")
    };
    ensure!(!s.is_zero(), "The step is 0");
    let count = i64::try_from(((b - a) / s).floor()).unwrap_or(i64::MAX);
    ensure!(
        count < 1_000_000,
        "The range from {from} to {to} is too long"
    );
    Ok((0..=count)
        .map(|i| Num(a + s * dashu::rational::RBig::from(i)))
        .collect())
}

fn flatten(e: &Expr, depth: usize, out: &mut Vec<Expr>) {
    for a in e.args() {
        if a.is("List") && depth > 0 {
            flatten(a, depth - 1, out);
        } else {
            out.push(a.clone());
        }
    }
}

pub fn on_each(e: &Expr, f: &mut dyn FnMut(&Expr) -> Expr) -> Expr {
    match e {
        Call(h, args)
            if matches!(
                &**h,
                "List" | "Rule" | "Equal" | "Less" | "LessEqual" | "And" | "Or"
            ) =>
        {
            Call(h.clone(), args.iter().map(|a| on_each(a, f)).collect())
        }
        _ => f(e),
    }
}

// Every part of a && b && {c, d}
pub fn flat_and(e: &Expr, out: &mut Vec<Expr>) {
    if e.is("And") || e.is("List") {
        e.args().iter().for_each(|a| flat_and(a, out));
    } else {
        out.push(e.clone());
    }
}

pub fn join(head: &str, args: Vec<Expr>) -> Expr {
    let (stop, skip) = if head == "And" {
        ("False", "True")
    } else {
        ("True", "False")
    };
    let mut out: Vec<Expr> = vec![];
    for a in args {
        if a.is_sym(stop) {
            return a;
        }
        if a.is(head) {
            for b in a.args() {
                if !out.contains(b) {
                    out.push(b.clone());
                }
            }
        } else if !a.is_sym(skip) && !out.contains(&a) {
            out.push(a);
        }
    }
    match out.len() {
        0 => sym(skip),
        1 => out.pop().unwrap(),
        _ => raw(head, out),
    }
}

fn end_sign(e: &Expr) -> i32 {
    match (e.infinite(), e.leading_minus()) {
        (false, _) => 0,
        (true, true) => -1,
        _ => 1,
    }
}

// Which value comes first. Numbers go by size, lists entry by entry, and the rest by how it is written
fn in_order(a: &Expr, b: &Expr) -> Ordering {
    if let (Num(p), Num(q)) = (a, b) {
        return p.cmp(q);
    }
    if a.is("List") && b.is("List") {
        let (p, q) = (a.args(), b.args());
        let each = p
            .iter()
            .zip(q)
            .map(|(x, y)| in_order(x, y))
            .find(|o| o.is_ne());
        return p.len().cmp(&q.len()).then(each.unwrap_or(Ordering::Equal));
    }
    match sign_of(&(a - b)) {
        Some(s) if a.letters().is_empty() && b.letters().is_empty() => s.cmp(&0),
        _ => a.cmp(b),
    }
}

// The floor or rounding of a number such as Pi. None when it lies too close to a jump to tell
pub fn stepped(head: &str, x: &Expr) -> Option<Expr> {
    let v = dashu::rational::RBig::try_from(settled(x, &Point::new(), 60)?).ok()?;
    let gap = dashu::rational::RBig::from_parts(1.into(), dashu::integer::UBig::from(10u8).pow(30));
    let (lo, hi) = (
        call(head, vec![Num(&v - &gap)]),
        call(head, vec![Num(v + gap)]),
    );
    (lo == hi && lo.num().is_some()).then_some(lo)
}

// The sign of a plain number. None if it has no value
pub fn sign_of(e: &Expr) -> Option<i32> {
    if let Num(n) = e {
        return Some(if n.is_zero() {
            0
        } else if super::expr::negative(n) {
            -1
        } else {
            1
        });
    }
    // Strictly increasing functions can agree to every available digit.
    if e.is("Plus")
        && let [a, b] = e.args()
    {
        let (p, a) = a.split_number();
        let (q, b) = b.split_number();
        if p == -q && a.head() == b.head() && matches!(a.head(), "Tanh" | "Erf") {
            let order = sign_of(&(&a.args()[0] - &b.args()[0]))?;
            return Some(if super::expr::negative(&p) {
                -order
            } else {
                order
            });
        }
    }
    let v = settled(e, &Point::new(), 20);
    match &v {
        Some(v) if is_neg(v) => return Some(-1),
        Some(v) if !is_zero(v) => return Some(1),
        _ => {}
    }
    // Tanh[60000] is too close to 1 to see the gap, but it never gets there
    match Facts::default().sign(e) {
        (1, 1) => Some(1),
        (-1, -1) => Some(-1),
        _ => v.map(|_| 0),
    }
}

// Do two formulas give the same numbers at random points?
pub fn agrees(a: &Expr, b: &Expr, facts: &Facts) -> bool {
    let mut letters = a.letters();
    letters.extend(b.letters());
    for seed in 1..=4 {
        let Some(at) = facts.sample(&letters, seed) else {
            break;
        };
        let mut real = Real::new(300);
        // The shorter form may have a value in more places, never in fewer
        let Some(x) = real.value(a, &at) else {
            continue;
        };
        let Some(y) = real.value(b, &at) else {
            return false;
        };
        if size(&x).min(size(&y)) < -(1 << 40) && !is_zero(&x) && !is_zero(&y) {
            continue;
        }
        if x != y && size(&(&x - &y)) > super::simplify::parts(a, &at, &mut real) - 150 {
            return false;
        }
    }
    !matches!(
        first_miss(a, b, facts),
        Some(Miss::Apart(_) | Miss::Blank(_, true))
    )
}

fn measured_slope(f: &Expr, x: &Name, d: &Expr, facts: &Facts) -> Option<bool> {
    let mut letters = f.letters();
    letters.extend(d.letters());
    letters.insert(x.clone());
    let mut good = 0;
    // ArcSin[x] only has a value between -1 and 1, so it can take a few tries to get there
    for seed in 1..=8 {
        if good == 3 {
            break;
        }
        let Some(at) = facts.sample(&letters, seed) else {
            break;
        };
        let mut real = Real::new(1200);
        let h = real.whole_power(&real.int(2), -300).unwrap();
        let mut ends = vec![];
        for sign in [1, -1] {
            let mut p = at.clone();
            *p.get_mut(x).unwrap() += real.int(sign) * &h;
            ends.push(real.value(f, &p));
        }
        let (Some(b), Some(a)) = (&ends[0], &ends[1]) else {
            continue;
        };
        let want = (b - a) / (real.int(2) * &h);
        let Some(got) = real.value(d, &at) else {
            return Some(false);
        };
        // Numbers this small are only stood in for
        if size(a).min(size(b)) < -(1 << 40) {
            continue;
        }
        // A slope of 0 comes out as rounding, which is measured against f itself
        let least = size(a).max(size(b)) - 200;
        if want != got && size(&(&want - &got)) > size(&want).max(least) - 170 {
            return Some(false);
        }
        good += 1;
    }
    (good > 0).then_some(true)
}

// Has the formula no value at all right next to the place?
fn empty_side(f: &Expr, x: &Expr, to: &Expr, up: bool, facts: &Facts) -> bool {
    let Sym(name) = x else { return false };
    let mut letters = f.letters();
    letters.extend(to.letters());
    letters.remove(name);
    let mut real = Real::new(400);
    for seed in 1..=8 {
        let Some(mut at) = facts.sample(&letters, seed) else {
            return false;
        };
        let Some(middle) = real.value(to, &at) else {
            return false;
        };
        for k in [40, 70, 100] {
            let step = real.whole_power(&real.int(2), -k).unwrap();
            at.insert(
                name.clone(),
                if up { &middle + step } else { &middle - step },
            );
            if real.value(f, &at).is_some() || real.huge {
                return false;
            }
        }
    }
    true
}

// Values close to the place must head for the limit. None when they cannot be worked out
pub fn near_limit(
    f: &Expr,
    x: &Expr,
    to: &Expr,
    up: bool,
    v: &Expr,
    facts: &Facts,
) -> Option<bool> {
    let Sym(name) = x else { return None };
    let mut letters = f.letters();
    letters.extend(to.letters());
    letters.remove(name);
    // With other letters in it, the limit has to fit whatever they are
    let seeds = if letters.is_empty() { 1 } else { 8 };
    let mut good = None;
    for seed in 1..=seeds {
        let at = facts.sample(&letters, seed)?;
        match heads_for(f, name, to, up, v, &at) {
            Some(false) => return Some(false),
            Some(true) => good = Some(true),
            None => {}
        }
    }
    good
}

fn heads_for(f: &Expr, name: &Name, to: &Expr, up: bool, v: &Expr, at: &Point) -> Option<bool> {
    let mut real = Real::new(3000);
    let mut gaps = vec![];
    for k in [120i64, 200, 400] {
        let h = real.whole_power(&real.int(2), -k)?;
        let place = if to.infinite() {
            let far = real.int(k * 5);
            if to.leading_minus() { -far } else { far }
        } else if up {
            real.value(to, at)? + h
        } else {
            real.value(to, at)? - h
        };
        let mut p = at.clone();
        p.insert(name.clone(), place);
        let got = real.value(f, &p)?;
        gaps.push(if v.infinite() {
            let far = if v.leading_minus() { -got } else { got };
            real.int(1) / far
        } else {
            got - real.value(v, at)?
        });
    }
    let [a, b, c] = [size(&gaps[0]), size(&gaps[1]), size(&gaps[2])];
    if v.infinite() && is_neg(&gaps[2]) {
        return Some(false);
    }
    // A gap that stays the same means it heads for something else
    let nearly = real.float(0.9);
    let smaller = |p: &super::real::Big, q: &super::real::Big| {
        use dashu::base::Abs;
        p.clone().abs() <= q.clone().abs() * &nearly
    };
    Some(
        c < -800
            || a < -800 && b < -800
            || smaller(&gaps[1], &gaps[0]) && smaller(&gaps[2], &gaps[1]),
    )
}

// Log[2] + Log[5] reads better as Log[10]. Only for showing, since split logs are easier to compare
fn gather_logs(e: &Expr) -> Expr {
    // Built anew, every log is split the same way
    e.swap_with(&mut |_| None).swap_with(&mut |sum| {
        let mut rest = vec![];
        let mut logs: Vec<(RBig, RBig)> = vec![];
        for t in sum.terms() {
            let (n, part) = t.split_number();
            match part.args() {
                [Num(k)] if part.is("Log") => logs.push((n, k.clone())),
                _ => rest.push(t),
            }
        }
        if logs.len() < 2 {
            return None;
        }
        let step = logs.iter().fold(RBig::ZERO, |g, l| gcd(&g, &l.0));
        let mut inside = RBig::ONE;
        for (n, k) in &logs {
            let times = i32::try_from((n / &step).numerator().clone()).ok()?;
            if times.abs() > 60 {
                return None;
            }
            inside *= pow(Num(k.clone()), int(times as i64)).num()?;
        }
        let most = UBig::from(1_000_000_000u32);
        if inside.numerator().clone().unsigned_abs() > most || *inside.denominator() > most {
            return None;
        }
        let (step, inside) = if inside < RBig::ONE {
            (-step, RBig::ONE / inside)
        } else {
            (step, inside)
        };
        let mut all: Vec<Expr> = rest.iter().map(gather_logs).collect();
        all.push(Num(step) * raw("Log", vec![Num(inside)]));
        Some(add(all))
    })
}

// A number rounded to this many digits, as an exact fraction
pub fn plain_number(v: &super::real::Big, digits: usize) -> Option<Expr> {
    let e = parse::parse(&name::decimal(v, digits)).ok()?;
    Some(e.swap_with(&mut |_| None))
}
