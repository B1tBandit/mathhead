use super::{
    calculus::diff,
    eval::Machine,
    expr::{Expr, Num, add, call, expand, gcd, int, list, pow, raw, sqrt, sym, truth},
    real::{Point, settled},
    simplify::{Facts, Verdict, is_zero_expr, tidy},
    solve,
};
use anyhow::{Result, anyhow, bail, ensure};
use dashu::{base::Abs, rational::RBig};

pub type Table = Vec<Vec<Expr>>;

fn vector(e: &Expr) -> Result<&[Expr]> {
    ensure!(
        e.is("List") && !e.args().iter().any(|a| a.is("List")),
        "Not a vector: {e}"
    );
    Ok(e.args())
}

fn table(e: &Expr) -> Result<Table> {
    let mut out = vec![];
    for r in e.args() {
        out.push(vector(r)?.to_vec());
    }
    ensure!(
        e.is("List") && !out.is_empty() && out.iter().all(|r| r.len() == out[0].len()),
        "Not a matrix: {e}"
    );
    Ok(out)
}

fn square(e: &Expr) -> Result<Table> {
    let m = table(e)?;
    ensure!(m.len() == m[0].len(), "The matrix is not square");
    Ok(m)
}

fn write(m: Table) -> Expr {
    list(m.into_iter().map(list).collect())
}

fn is_table(e: &Expr) -> bool {
    e.args().first().is_some_and(|r| r.is("List"))
}

fn dot(a: &Expr, b: &Expr) -> Result<Expr> {
    if is_table(a) {
        let mut out = vec![];
        for r in a.args() {
            out.push(dot(r, b)?);
        }
        return Ok(list(out));
    }
    let a = vector(a)?;
    ensure!(
        a.len() == b.args().len(),
        "The sizes do not match for a dot product"
    );
    if is_table(b) {
        let b = table(b)?;
        let mut out = vec![];
        for c in 0..b[0].len() {
            out.push(add(a.iter().zip(&b).map(|(x, row)| x * &row[c]).collect()));
        }
        return Ok(list(out));
    }
    Ok(add(a.iter().zip(vector(b)?).map(|(x, y)| x * y).collect()))
}

fn identity(n: usize) -> Table {
    (0..n)
        .map(|r| (0..n).map(|c| int(i64::from(r == c))).collect())
        .collect()
}

// Smaller and smaller determinants along the row with the most zeros
fn det(m: &Table, facts: &Facts) -> Expr {
    if m.len() == 1 {
        return m[0][0].clone();
    }
    let zeros = |r: &Vec<Expr>| r.iter().filter(|e| e.is_zero()).count();
    let r = (0..m.len()).max_by_key(|&r| zeros(&m[r])).unwrap();
    let mut out = vec![];
    for c in 0..m.len() {
        if m[r][c].is_zero() {
            continue;
        }
        let sign = if (r + c) % 2 == 0 { 1 } else { -1 };
        out.push(int(sign) * &m[r][c] * det(&without(m, r, c), facts));
    }
    tidy(&add(out), facts)
}

fn without(m: &Table, r: usize, c: usize) -> Table {
    let mut out = m.clone();
    out.remove(r);
    for row in &mut out {
        row.remove(c);
    }
    out
}

fn inverse(m: &Table, facts: &Facts) -> Result<Table> {
    let n = m.len();
    let d = det(m, facts);
    ensure!(!d.is_zero(), "The matrix has no inverse");
    if n == 1 {
        return Ok(vec![vec![int(1) / d]]);
    }
    let mut out = vec![];
    for r in 0..n {
        let mut row = vec![];
        for c in 0..n {
            let sign = if (r + c) % 2 == 0 { 1 } else { -1 };
            row.push(int(sign) * det(&without(m, c, r), facts) / &d);
        }
        out.push(row);
    }
    Ok(out)
}

// x' = M x from each unit vector gives the columns of E^M
fn exponential(m: &Table, facts: &Facts) -> Result<(Table, super::name::Known)> {
    let n = m.len();
    let t = sym("t$");
    let names: Vec<Expr> = (0..n).map(|i| sym(&format!("y{i}$"))).collect();
    let value = |i: usize, at: &Expr| raw(&format!("y{i}$"), vec![at.clone()]);
    let mut out = vec![vec![int(0); n]; n];
    let mut how = None;
    for c in 0..n {
        let mut eqs = vec![];
        for (r, row) in m.iter().enumerate() {
            let slope = raw("Derivative", vec![int(1), names[r].clone(), t.clone()]);
            let right = add(row
                .iter()
                .enumerate()
                .map(|(k, a)| a * value(k, &t))
                .collect());
            eqs.push(raw("Equal", vec![slope, right]));
            eqs.push(raw(
                "Equal",
                vec![value(r, &int(0)), int(i64::from(r == c))],
            ));
        }
        let (y, known) = solve::dsolve(&eqs, &names, &t, facts)
            .map_err(|_| anyhow!("MatrixExp: no exact form found. Eigenvalues that are fractions or square roots are covered"))?;
        for (r, e) in y.iter().enumerate() {
            out[r][c] = e.swap(&t, &int(1));
        }
        how = Some(known);
    }
    Ok((out, how.unwrap()))
}

fn is_nought(e: &Expr, facts: &Facts) -> bool {
    e.is_zero() || matches!(is_zero_expr(e, facts), Verdict::Proven | Verdict::Likely(_))
}

// The matrix with x taken off its diagonal
fn less(t: &Table, x: &Expr) -> Table {
    let mut out = t.clone();
    for (i, r) in out.iter_mut().enumerate() {
        r[i] = &r[i] - x;
    }
    out
}

fn eigenvalues(m: &mut Machine, head: &str, t: &Table) -> Result<Vec<Expr>> {
    let facts = m.facts.clone();
    let x = sym("e$");
    let p = det(&less(t, &x), &facts);
    let mut out = vec![];
    for r in solve::roots_of(&p, &x, &facts).map_err(|e| anyhow!("{head}: {e}"))? {
        // A double root is a root of the slope too, and is listed twice
        let mut slope = p.clone();
        loop {
            out.push(r.clone());
            slope = diff(&slope, &x);
            if !is_nought(&slope.swap(&x, &r), &facts) {
                break;
            }
        }
    }
    // The farthest from 0 comes first
    let mut far = vec![];
    for r in &out {
        far.extend(settled(r, &Point::new(), 30).map(|v| (v.abs(), r.clone())));
    }
    if far.len() == out.len() {
        far.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
        out = far.into_iter().map(|f| f.1).collect();
    }
    if out.len() < t.len() {
        m.say(format!(
            "{head}: only the real ones are listed. {} of {} are complex or could not be placed.",
            t.len() - out.len(),
            t.len()
        ));
    }
    m.mention_range(head, &out, None);
    Ok(out)
}

// Rows worked down until each starts with a 1 that is alone in its column. Also gives those columns
fn steps(t: &Table, facts: &Facts) -> (Table, Vec<usize>) {
    let mut t = t.clone();
    let mut starts = vec![];
    for c in 0..t[0].len() {
        let r = starts.len();
        let Some(k) = (r..t.len()).find(|k| !is_nought(&t[*k][c], facts)) else {
            for row in &mut t[r..] {
                row[c] = int(0);
            }
            continue;
        };
        t.swap(r, k);
        let lead = t[r][c].clone();
        for e in &mut t[r] {
            *e = tidy(&(&*e / &lead), facts);
        }
        for k in 0..t.len() {
            if k != r && !t[k][c].is_zero() {
                let by = t[k][c].clone();
                for j in 0..t[k].len() {
                    t[k][j] = tidy(&(&t[k][j] - &by * &t[r][j]), facts);
                }
            }
        }
        starts.push(c);
    }
    (t, starts)
}

// Directions the matrix sends to 0
pub fn null_space(t: &Table, facts: &Facts) -> Table {
    let (rows, starts) = steps(t, facts);
    let mut out = vec![];
    for c in (0..t[0].len()).rev().filter(|c| !starts.contains(c)) {
        let mut v = vec![int(0); t[0].len()];
        v[c] = int(1);
        for (r, s) in starts.iter().enumerate() {
            v[*s] = -&rows[r][c];
        }
        // Without fractions, where all of them are plain
        let plain: Option<Vec<_>> = v.iter().map(|e| e.num()).collect();
        if let Some(by) = plain.and_then(|n| n.into_iter().cloned().reduce(|a, b| gcd(&a, &b))) {
            v = v.iter().map(|e| e / Num(by.clone())).collect();
        }
        out.push(v);
    }
    out
}

pub fn apply(m: &mut Machine, head: &str, args: &[Expr]) -> Option<Result<Expr>> {
    let known = [
        "Dot",
        "Transpose",
        "IdentityMatrix",
        "DiagonalMatrix",
        "Det",
        "Inverse",
        "Tr",
        "Cross",
        "Norm",
        "Normalize",
        "LinearSolve",
        "MatrixPower",
        "MatrixExp",
        "Eigenvalues",
        "Eigenvectors",
        "Eigensystem",
        "CharacteristicPolynomial",
        "RowReduce",
        "MatrixRank",
        "NullSpace",
        "LeastSquares",
        "SingularValueList",
        "PositiveDefiniteMatrixQ",
        "SymmetricMatrixQ",
        "OrthogonalMatrixQ",
        "VectorAngle",
        "Projection",
        "KroneckerProduct",
        "KroneckerDelta",
        "EuclideanDistance",
        "SquaredEuclideanDistance",
        "ManhattanDistance",
        "RotationMatrix",
        "EulerMatrix",
        "RollPitchYawMatrix",
        "Outer",
        "Grad",
        "Div",
        "Curl",
        "Laplacian",
    ];
    known.contains(&head).then(|| run(m, head, args))
}

fn run(m: &mut Machine, head: &str, args: &[Expr]) -> Result<Expr> {
    let facts = m.facts.clone();
    let second = || {
        args.get(1)
            .ok_or_else(|| anyhow!("{head} needs two inputs"))
    };
    match head {
        "Dot" => {
            let mut out = args[0].clone();
            for b in &args[1..] {
                if !out.is("List") || !b.is("List") {
                    bail!("A dot product needs lists on both sides. Use * for plain numbers");
                }
                out = dot(&out, b)?;
            }
            Ok(out)
        }
        "Transpose" => {
            let t = table(&args[0])?;
            let mut out = vec![];
            for c in 0..t[0].len() {
                out.push(t.iter().map(|r| r[c].clone()).collect());
            }
            Ok(write(out))
        }
        "IdentityMatrix" => {
            let n = args[0].whole().filter(|n| (1..=100).contains(n));
            Ok(write(identity(
                n.ok_or_else(|| anyhow!("{head} needs a size"))? as usize,
            )))
        }
        "DiagonalMatrix" => {
            let v = vector(&args[0])?;
            let mut out = identity(v.len());
            for (i, x) in v.iter().enumerate() {
                out[i][i] = x.clone();
            }
            Ok(write(out))
        }
        "Det" => {
            let t = square(&args[0])?;
            ensure!(t.len() <= 9, "The matrix is too large for this");
            Ok(m.short(&det(&t, &facts), &facts))
        }
        "Inverse" => {
            let t = square(&args[0])?;
            ensure!(t.len() <= 8, "The matrix is too large for this");
            let mut out = inverse(&t, &facts)?;
            for e in out.iter_mut().flatten() {
                *e = m.short(e, &facts);
            }
            Ok(write(out))
        }
        "Tr" => {
            let t = square(&args[0])?;
            Ok(add((0..t.len()).map(|i| t[i][i].clone()).collect()))
        }
        "Cross" => {
            let (a, b) = (vector(&args[0])?, vector(second()?)?);
            ensure!(
                a.len() == 3 && b.len() == 3,
                "Cross needs two vectors of length 3"
            );
            let part = |i: usize, j: usize| &a[i] * &b[j] - &a[j] * &b[i];
            Ok(list(vec![part(1, 2), part(2, 0), part(0, 1)]))
        }
        "Norm" | "Normalize" => {
            let v = vector(&args[0])?;
            if let Some(p) = args.get(1) {
                let sizes: Vec<Expr> = v.iter().map(|x| call("Abs", vec![x.clone()])).collect();
                if p.is_sym("Infinity") {
                    return m.apply("Max", sizes);
                }
                ensure!(
                    p.num().is_some_and(|p| *p >= RBig::ONE),
                    "{head} needs 1 or more, or Infinity"
                );
                let sum = add(sizes.into_iter().map(|x| pow(x, p.clone())).collect());
                return Ok(pow(sum, int(1) / p));
            }
            let size = sqrt(add(v.iter().map(|x| pow(x.clone(), int(2))).collect()));
            if head == "Norm" {
                return Ok(size);
            }
            if size.is_zero() {
                return Ok(args[0].clone());
            }
            Ok(list(v.iter().map(|x| x / &size).collect()))
        }
        "LinearSolve" => {
            let (t, b) = (table(&args[0])?, vector(second()?)?);
            ensure!(t.len() == b.len(), "The sizes do not match");
            let rows = t
                .into_iter()
                .zip(b)
                .map(|(mut r, x)| {
                    r.push(x.clone());
                    r
                })
                .collect();
            let out = solve::solve_rows(rows, &facts)
                .ok_or_else(|| anyhow!("There is no single solution"))?;
            Ok(list(out.iter().map(|e| m.short(e, &facts)).collect()))
        }
        "MatrixPower" => {
            let t = square(&args[0])?;
            let n = second()?.whole().filter(|n| n.abs() <= 200);
            let n = n.ok_or_else(|| anyhow!("Only whole powers are covered"))?;
            let base = write(if n < 0 {
                inverse(&t, &facts)?
            } else {
                t.clone()
            });
            let mut out = write(identity(t.len()));
            for _ in 0..n.abs() {
                out = dot(&out, &base)?;
            }
            Ok(out)
        }
        "MatrixExp" => {
            let (out, known) = exponential(&square(&args[0])?, &facts)?;
            m.note(head, &known);
            m.mention_range(head, &out.concat(), None);
            Ok(write(out))
        }
        "Eigenvalues" => Ok(list(eigenvalues(m, head, &square(&args[0])?)?)),
        "Eigenvectors" | "Eigensystem" => {
            let t = square(&args[0])?;
            let all = eigenvalues(m, head, &t)?;
            let mut out = vec![];
            for (i, r) in all.iter().enumerate() {
                if all[..i].contains(r) {
                    continue;
                }
                let mut found = null_space(&less(&t, r), &facts);
                // A repeated value can have too few directions, and a row of zeros stands for each one missing
                let times = all.iter().filter(|o| *o == r).count();
                found.resize(times, vec![int(0); t.len()]);
                for v in found {
                    out.push(list(v.iter().map(|e| m.short(e, &facts)).collect()));
                }
            }
            Ok(if head == "Eigenvectors" {
                list(out)
            } else {
                list(vec![list(all), list(out)])
            })
        }
        "CharacteristicPolynomial" => {
            let p = det(&less(&square(&args[0])?, second()?), &facts);
            Ok(expand(&p))
        }
        "RowReduce" => Ok(write(steps(&table(&args[0])?, &facts).0)),
        "MatrixRank" => Ok(int(steps(&table(&args[0])?, &facts).1.len() as i64)),
        "NullSpace" => Ok(write(null_space(&table(&args[0])?, &facts))),
        "LeastSquares" => {
            let turned = run(m, "Transpose", &args[..1])?;
            let (left, right) = (dot(&turned, &args[0])?, dot(&turned, second()?)?);
            run(m, "LinearSolve", &[left, right])
        }
        "SingularValueList" => {
            let turned = run(m, "Transpose", &args[..1])?;
            let both = square(&dot(&turned, &args[0])?)?;
            let mut out = vec![];
            for v in eigenvalues(m, head, &both)? {
                if !is_nought(&v, &facts) {
                    out.push(m.short(&sqrt(v), &facts));
                }
            }
            Ok(list(out))
        }
        "PositiveDefiniteMatrixQ" => {
            let t = square(&args[0])?;
            let n = t.len();
            ensure!(n <= 9, "The matrix is too large for this");
            // Every corner of the even part has a determinant above 0
            let mut even = t.clone();
            for r in 0..n {
                for c in 0..n {
                    even[r][c] = (&t[r][c] + &t[c][r]) / int(2);
                }
            }
            for k in 1..=n {
                let corner = even[..k].iter().map(|r| r[..k].to_vec()).collect();
                let d = m.short(&det(&corner, &facts), &facts);
                match facts.sign(&d) {
                    (1, 1) => {}
                    (_, 0 | -1) => return Ok(truth(false)),
                    _ => bail!("{head}: whether {d} is above 0 is not known"),
                }
            }
            Ok(truth(true))
        }
        "SymmetricMatrixQ" | "OrthogonalMatrixQ" => {
            let t = table(&args[0])?;
            let turned = run(m, "Transpose", &args[..1])?;
            let (a, b) = if head == "SymmetricMatrixQ" {
                if t.len() != t[0].len() {
                    return Ok(truth(false));
                }
                (args[0].clone(), turned)
            } else {
                (dot(&args[0], &turned)?, write(identity(t.len())))
            };
            for (p, q) in table(&a)?.iter().flatten().zip(table(&b)?.iter().flatten()) {
                match is_zero_expr(&(p - q), &facts) {
                    Verdict::Proven => {}
                    Verdict::False(_) => return Ok(truth(false)),
                    _ => bail!("{head}: whether {p} is {q} is not settled"),
                }
            }
            Ok(truth(true))
        }
        "VectorAngle" => {
            let (a, b) = (&args[0], second()?);
            let sizes =
                run(m, "Norm", std::slice::from_ref(a))? * run(m, "Norm", std::slice::from_ref(b))?;
            ensure!(!sizes.is_zero(), "A vector of length 0 has no direction");
            let c = m.short(&(dot(a, b)? / sizes), &facts);
            Ok(call("ArcCos", vec![c]))
        }
        "Projection" => {
            let (a, b) = (&args[0], second()?);
            let size = dot(b, b)?;
            ensure!(!size.is_zero(), "A vector of length 0 has no direction");
            let share = m.short(&(dot(a, b)? / size), &facts);
            Ok(list(vector(b)?.iter().map(|x| x * &share).collect()))
        }
        "KroneckerProduct" => {
            let (a, b) = (table(&args[0])?, table(second()?)?);
            let mut out = vec![];
            for r in &a {
                for s in &b {
                    out.push(
                        r.iter()
                            .flat_map(|x| s.iter().map(move |y| x * y))
                            .collect(),
                    );
                }
            }
            Ok(write(out))
        }
        "KroneckerDelta" => {
            let first = if args.len() == 1 {
                int(0)
            } else {
                args[0].clone()
            };
            for a in args {
                match is_zero_expr(&(a - &first), &facts) {
                    Verdict::Proven => {}
                    Verdict::False(_) if a.letters().is_empty() && first.letters().is_empty() => {
                        return Ok(int(0));
                    }
                    _ => bail!("{head} needs plain numbers here"),
                }
            }
            Ok(int(1))
        }
        "EuclideanDistance" | "SquaredEuclideanDistance" | "ManhattanDistance" => {
            let one = |e: &Expr| {
                if e.is("List") {
                    e.args().to_vec()
                } else {
                    vec![e.clone()]
                }
            };
            let (a, b) = (one(&args[0]), one(second()?));
            ensure!(a.len() == b.len(), "The vectors differ in length");
            let mut sum = vec![];
            for (p, q) in a.iter().zip(&b) {
                sum.push(if head == "ManhattanDistance" {
                    call("Abs", vec![p - q])
                } else {
                    pow(p - q, int(2))
                });
            }
            Ok(if head == "EuclideanDistance" {
                sqrt(add(sum))
            } else {
                add(sum)
            })
        }
        "EulerMatrix" | "RollPitchYawMatrix" => {
            let angles = vector(&args[0])?;
            let axes = match args.get(1) {
                Some(a) => vector(a)?.to_vec(),
                None if head == "EulerMatrix" => vec![int(3), int(2), int(3)],
                None => vec![int(3), int(2), int(1)],
            };
            ensure!(
                angles.len() == 3 && axes.len() == 3,
                "{head} needs three angles"
            );
            let mut out = write(identity(3));
            for (angle, axis) in angles.iter().zip(&axes) {
                let k = axis.whole().filter(|k| (1..=3).contains(k));
                let k = k.ok_or_else(|| anyhow!("An axis is 1, 2 or 3"))? as usize;
                let turn = run(
                    m,
                    "RotationMatrix",
                    &[angle.clone(), list(identity(3).remove(k - 1))],
                )?;
                // Euler's angles turn the axes along with the body. Roll, pitch and yaw keep them still
                out = if head == "EulerMatrix" {
                    dot(&out, &turn)?
                } else {
                    dot(&turn, &out)?
                };
            }
            Ok(out)
        }
        // From one direction to another, along the shorter way
        "RotationMatrix" if args[0].is("List") => {
            let [from, to] = args[0].args() else {
                bail!("{head} needs an angle, or {{from, to}}")
            };
            let (u, v) = (
                run(m, "Normalize", std::slice::from_ref(from))?,
                run(m, "Normalize", std::slice::from_ref(to))?,
            );
            let (u, v) = (vector(&u)?.to_vec(), vector(&v)?.to_vec());
            for one in [&u, &v] {
                ensure!(
                    !one.iter().all(|e| e.is_zero()),
                    "A vector of length 0 has no direction"
                );
            }
            ensure!(u.len() == v.len(), "The vectors differ in length");
            if let ([a, b], [c, d]) = (&u[..], &v[..]) {
                let along = m.short(&(a * c + b * d), &facts);
                let across = m.short(&(a * d - b * c), &facts);
                return Ok(write(vec![
                    vec![along.clone(), -&across],
                    vec![across, along],
                ]));
            }
            let near = m.short(&(int(1) + dot(&list(u.clone()), &list(v.clone()))?), &facts);
            ensure!(
                !is_nought(&near, &facts),
                "The vectors point in opposite directions, so there is more than one such rotation"
            );
            let n = u.len();
            let mut side = vec![vec![int(0); n]; n];
            for r in 0..n {
                for c in 0..n {
                    side[r][c] = &v[r] * &u[c] - &u[r] * &v[c];
                }
            }
            let twice = table(&dot(&write(side.clone()), &write(side.clone()))?)?;
            let mut out = identity(n);
            for r in 0..n {
                for c in 0..n {
                    let e = &out[r][c] + &side[r][c] + &twice[r][c] / &near;
                    out[r][c] = m.short(&e, &facts);
                }
            }
            Ok(write(out))
        }
        "RotationMatrix" => {
            let (c, s) = (
                call("Cos", vec![args[0].clone()]),
                call("Sin", vec![args[0].clone()]),
            );
            let Some(axis) = args.get(1) else {
                return Ok(write(vec![vec![c.clone(), -&s], vec![s, c]]));
            };
            // Rodrigues, with the axis at length 1
            let u = run(m, "Normalize", std::slice::from_ref(axis))?;
            let u = vector(&u)?;
            ensure!(u.len() == 3, "The axis needs 3 entries");
            let side = [
                [int(0), -&u[2], u[1].clone()],
                [u[2].clone(), int(0), -&u[0]],
                [-&u[1], u[0].clone(), int(0)],
            ];
            let mut out = vec![];
            for r in 0..3 {
                let mut row = vec![];
                for k in 0..3 {
                    let same = if r == k { c.clone() } else { int(0) };
                    row.push(same + &s * &side[r][k] + (int(1) - &c) * &u[r] * &u[k]);
                }
                out.push(row);
            }
            Ok(write(out))
        }
        "Outer" => {
            ensure!(
                args.len() == 3 && args[0].is_sym("Times"),
                "Only Outer[Times, a, b] is covered"
            );
            let (a, b) = (vector(&args[1])?, vector(&args[2])?);
            Ok(write(
                a.iter()
                    .map(|x| b.iter().map(|y| x * y).collect())
                    .collect(),
            ))
        }
        _ => {
            let vars = vector(second()?)?.to_vec();
            let each = list(vec![list(vars.clone())]);
            let slopes = m.apply("D", vec![args[0].clone(), each.clone()])?;
            match head {
                "Grad" => Ok(slopes),
                "Div" => run(m, "Tr", &[slopes]),
                "Curl" => {
                    let j = square(&slopes)?;
                    ensure!(j.len() == 3, "Curl needs 3 entries and 3 letters");
                    let part = |i: usize, k: usize| &j[k][i] - &j[i][k];
                    Ok(list(vec![part(1, 2), part(2, 0), part(0, 1)]))
                }
                _ => {
                    let second = m.apply("D", vec![slopes, each])?;
                    let sum = run(m, "Tr", &[second])?;
                    Ok(m.short(&sum, &facts))
                }
            }
        }
    }
}
