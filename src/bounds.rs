use super::{
    eval::{clip, join},
    expr::{Call, Expr, Name, int, negate, truth},
    range::{Range, Tape},
    real::{Point, Real, settled},
    rust::{at_place, line_up, round},
    search::{Need, cases, first_piecewise},
};
use anyhow::{Result, bail, ensure};
use dashu::rational::RBig;
use std::collections::VecDeque;

// Boxes to look at before giving up on a formula
const MOST: usize = 40_000;

// The smallest box, as a share of the whole range
const FINEST: f64 = 1e-6;

// A formula without cases in it, and when it is used
struct Part {
    e: Expr,
    tape: Tape,
    when: Expr,
    // Any one of these lists is enough. None when the test cannot be followed
    cases: Option<Vec<Vec<Guard>>>,
}

// The two sides round separately. Comparing their algebraic difference
// can rule out a branch that the generated code actually takes.
struct Guard {
    left: Tape,
    right: Tape,
    test: Need,
}

impl Guard {
    fn possible(&self, a: Range, b: Range) -> bool {
        match self.test {
            Need::Above => a.lo < b.hi,
            Need::AtLeast => a.lo <= b.hi,
            Need::Zero => a.lo <= b.hi && b.lo <= a.hi,
        }
    }

    fn allows(&self, at: &[Range]) -> bool {
        let mut steps = vec![];
        self.possible(
            self.left.run(at, &mut steps),
            self.right.run(at, &mut steps),
        )
    }

    fn holds_at(&self, at: &[f64], round: impl Fn(f64) -> f64 + Copy) -> bool {
        let mut steps = vec![];
        let side = |x| Range::point(x);
        self.possible(
            side(self.left.steps(at, &mut steps, round)),
            side(self.right.steps(at, &mut steps, round)),
        )
    }
}

// Keep the order of operations when selecting a branch.
fn select(e: &Expr, choice: &Expr, value: &Expr) -> Expr {
    if e == choice {
        return value.clone();
    }
    match e {
        Call(h, args) => Call(
            h.clone(),
            args.iter().map(|a| select(a, choice, value)).collect(),
        ),
        _ => e.clone(),
    }
}

// A place where no limit on the size was found, and one right next to it
pub struct Open {
    pub at: Vec<f64>,
    pub near: Vec<f64>,
}

// The range of every input, and the type its values are stored in
pub struct Span<'a> {
    pub names: &'a [Name],
    pub range: &'a [Range],
    pub ty: &'static str,
    // The sums that the code shares with its functions
    pub sums: &'a [Expr],
}

impl Span<'_> {
    // Follows a formula over the whole range box by box, so no pole or peak hides between samples.
    // A value that does not fit is an error. Gives the places where that could not be told
    pub fn follow<'a>(
        &self,
        e: &Expr,
        samples: impl Iterator<Item = &'a [f64]> + Clone,
    ) -> Result<Vec<Open>> {
        let mut parts = vec![];
        self.split(e, &truth(true), &mut parts, true)?;
        let mut open = vec![];
        for p in &parts {
            for row in samples.clone() {
                self.check(p, row)?;
            }
            self.walk(p, &mut open)?;
        }
        Ok(open)
    }

    // A finite branch can still give the wrong value after rounding. Include
    // the extra rows near poles, which only become known after the range check.
    pub fn check_choices<'a>(
        &self,
        e: &Expr,
        rows: impl Iterator<Item = (&'a [f64], f64, f64)>,
    ) -> Result<()> {
        let mut parts = vec![];
        self.split(e, &truth(true), &mut parts, false)?;
        let rounded = |x| round(x, self.ty);
        let mut steps = vec![];
        for (at, want, allowed) in rows {
            for part in &parts {
                let Some(cases) = &part.cases else { continue };
                if cases
                    .iter()
                    .any(|case| case.iter().all(|g| g.holds_at(at, rounded)))
                {
                    let got = part.tape.steps(at, &mut steps, rounded);
                    ensure!(
                        rounded((got - want).abs()) <= allowed,
                        "The rounded branch at {} gives {got}, expected {want}. Rewrite the formula",
                        at_place(self.names, at)
                    );
                }
            }
        }
        Ok(())
    }

    fn split(&self, e: &Expr, when: &Expr, out: &mut Vec<Part>, tests: bool) -> Result<()> {
        ensure!(out.len() < 200, "Too many cases to check the range");
        let Some(choice) = first_piecewise(e) else {
            let tape = |side: &Expr| {
                Tape::for_code(&line_up(side, self.sums, self.ty), self.names, self.ty)
            };
            let guard = |c: &Expr| {
                let test = match c.head() {
                    "Less" => Need::Above,
                    "LessEqual" => Need::AtLeast,
                    "Equal" => Need::Zero,
                    _ => return None,
                };
                Some(Guard {
                    left: tape(&c.args()[0]).ok()?,
                    right: tape(&c.args()[1]).ok()?,
                    test,
                })
            };
            let read =
                |all: Vec<Vec<Expr>>| all.iter().map(|c| c.iter().map(guard).collect()).collect();
            out.push(Part {
                e: e.clone(),
                tape: tape(e)?,
                when: when.clone(),
                cases: cases(when).ok().and_then(read),
            });
            return Ok(());
        };
        // A test is only reached when the ones before it failed
        let mut rest = when.clone();
        for pair in choice.args()[0].args() {
            let (value, test) = (&pair.args()[0], &pair.args()[1]);
            if tests {
                self.split_test(test, &rest, out)?;
            }
            let here = join("And", vec![rest.clone(), test.clone()]);
            self.split(&select(e, &choice, value), &here, out, tests)?;
            rest = join("And", vec![rest, negate(test)]);
        }
        let last = choice.args().get(1).cloned().unwrap_or(int(0));
        self.split(&select(e, &choice, &last), &rest, out, tests)
    }

    // Both sides of a test are worked out too
    fn split_test(&self, test: &Expr, when: &Expr, out: &mut Vec<Part>) -> Result<()> {
        let mut rest = when.clone();
        for a in test.args() {
            match test.head() {
                "And" | "Or" => {
                    self.split_test(a, &rest, out)?;
                    let next = if test.is("And") { a.clone() } else { negate(a) };
                    rest = join("And", vec![rest, next]);
                }
                "Not" => self.split_test(a, when, out)?,
                _ => self.split(a, when, out, true)?,
            }
        }
        Ok(())
    }

    fn walk(&self, p: &Part, open: &mut Vec<Open>) -> Result<()> {
        // Widest first, so whatever is left when the count runs out is small everywhere
        let mut boxes = VecDeque::from([self.range.to_vec()]);
        let mut seen = vec![];
        let mut count = 0;
        while let Some(at) = boxes.pop_front() {
            let Some(at) = self.loose(p, at, &mut seen) else {
                continue;
            };
            let middle: Vec<f64> = at.iter().map(|r| r.middle()).collect();
            self.check(p, &middle)?;
            count += 1;
            let used = p.tape.behind(&seen, at.len(), |r| self.fits(r));
            match self.widest(&at, &used).filter(|_| count < MOST) {
                Some(i) => {
                    for (lo, hi) in [(at[i].lo, middle[i]), (middle[i], at[i].hi)] {
                        let mut half = at.clone();
                        half[i] = Range {
                            lo,
                            hi,
                            solid: true,
                            off: at[i].off || lo > 0.0 || hi < 0.0,
                        };
                        boxes.push_back(half);
                    }
                }
                None => self.leave(p, &at, middle, open)?,
            }
        }
        Ok(())
    }

    // What is left of a box under the test, unless every step is sure to fit there
    fn loose(&self, p: &Part, at: Vec<Range>, seen: &mut Vec<Range>) -> Option<Vec<Range>> {
        if let Some(cases) = &p.cases
            && !cases.iter().any(|case| case.iter().all(|g| g.allows(&at)))
        {
            return None;
        }
        p.tape.run(&at, seen);
        seen.iter().any(|r| !self.fits(r)).then_some(at)
    }

    fn fits(&self, r: &Range) -> bool {
        r.solid && !r.empty() && r.lo.is_finite() && r.hi.is_finite()
    }

    // The letter to split a box along, among those that matter
    fn widest(&self, at: &[Range], used: &[bool]) -> Option<usize> {
        let half = |r: &Range| r.hi / 2.0 - r.lo / 2.0;
        let mut best = None;
        let mut most = FINEST;
        for i in (0..at.len()).filter(|i| used[*i]) {
            let share = half(&at[i]) / half(&self.range[i]);
            if share > most {
                (best, most) = (Some(i), share);
            }
        }
        best
    }

    // One place, worked out step by step as the code will
    fn check(&self, p: &Part, at: &[f64]) -> Result<()> {
        let ty = self.ty;
        let mut row = vec![];
        for (x, r) in at.iter().zip(self.range) {
            row.push(round(*x, ty).clamp(r.lo, r.hi));
        }
        let rounded = |x| round(x, ty);
        let mut steps = vec![];
        p.tape.steps(&row, &mut steps, rounded);
        if steps.iter().all(|v| v.is_finite()) {
            return Ok(());
        }
        let mut real = Real::new(400);
        let exact: Vec<_> = row.iter().map(|x| real.float(*x)).collect();
        let place: Point = self.names.iter().cloned().zip(exact).collect();
        let used = match &p.cases {
            Some(all) => all
                .iter()
                .any(|c| c.iter().all(|c| c.holds_at(&row, rounded))),
            None => real.holds(&p.when, &place) != Some(false),
        };
        if !used {
            return Ok(());
        }
        let (e, at) = (clip(&p.e), at_place(self.names, &row));
        let Some(v) = settled(&p.e, &place, 20) else {
            bail!("{e} has no finite value at {at}. Handle that case or change the range");
        };
        ensure!(
            round(v.to_f64().value(), ty).is_finite(),
            "{e} is too big for {ty} at {at}. Change the range"
        );
        bail!(
            "{e} fits in {ty} at {at}, but a step on the way there does not. Write it another way"
        )
    }

    // Too small to split again. A true pole still shows on the way to the simplest place in the box
    fn leave(&self, p: &Part, at: &[Range], near: Vec<f64>, open: &mut Vec<Open>) -> Result<()> {
        let mut spot = vec![];
        for r in at {
            spot.push(simplest(r));
        }
        self.check(p, &spot)?;
        for step in [1e-3, 1e-8, 1e-16, 1e-40, 1e-120, 1e-300, 1e-317] {
            let closer = |(a, b): (&f64, &f64)| a + (b - a) * step;
            let row: Vec<f64> = spot.iter().zip(&near).map(closer).collect();
            self.check(p, &row)?;
        }
        open.push(Open { at: spot, near });
        Ok(())
    }
}

// The number in a range that is shortest to write, both ends included
fn simplest(r: &Range) -> f64 {
    let (Ok(lo), Ok(hi)) = (RBig::try_from(r.lo), RBig::try_from(r.hi)) else {
        return r.lo;
    };
    if r.lo <= 0.0 && r.hi >= 0.0 || lo == hi {
        return if lo == hi { r.lo } else { 0.0 };
    }
    let all = [RBig::simplest_in(lo.clone(), hi.clone()), lo, hi];
    let best = all.iter().min_by_key(|q| q.denominator()).unwrap();
    best.to_f64().value()
}
