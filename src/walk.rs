use super::{
    calculus::{diff, line},
    eval::sign_of,
    expr::{Expr, Name, Num, Sym, add, int, ratio, raw},
    matrix::null_space,
    minimize::gap,
    name::ten,
    real::{Big, Point, Real, is_neg, plain, settled, size},
    search::tight_box,
    simplify::{Facts, simplify},
};
use dashu::{base::Abs, rational::RBig};
use std::time::Instant;

// The most lines to try from one point
const MOST: usize = 60;
const LEVEL: &str = "Other places come so close to this value that no digits tell which is lowest. Take the place as one of many.";
const CUT_SHORT: &str = "Time ran out before every way down from this place was tried, so another place may be lower by less than the digits show.";

// A straight limit. The gap is never below 0, and the slope is how fast it opens along each letter
struct Edge {
    gap: Expr,
    slope: Vec<Expr>,
}

struct Walk<'a> {
    f: &'a Expr,
    conditions: Vec<Expr>,
    letters: Vec<Expr>,
    from: Vec<Expr>,
    edges: Vec<Edge>,
    slopes: Vec<Expr>,
    until: Instant,
    doubt: Option<&'static str>,
}

fn along(slope: &[Expr], way: &[Expr]) -> Expr {
    add(slope.iter().zip(way).map(|(a, b)| a * b).collect())
}

pub struct Walked {
    // A lower point, if there is one
    pub to: Option<Vec<Expr>>,
    // Why some other point may still be lower, by less than the digits show
    pub doubt: Option<&'static str>,
}

// Walks down from a point in straight lines, from limit to limit.
// It works in exact fractions, since next to y^2 the slope of Exp[-1000 x] rounds to 0 long before it is 0
pub fn walk_down(
    f: &Expr,
    conditions: &[Expr],
    names: &[Name],
    from: &[Expr],
    until: Instant,
) -> Option<Walked> {
    let letters: Vec<Expr> = names.iter().cloned().map(Sym).collect();
    let mut gaps: Vec<Expr> = conditions.iter().map(gap).collect();
    for (x, r) in letters.iter().zip(tight_box(conditions, names).ok()?) {
        gaps.extend(RBig::try_from(r.lo).map(|lo| x - Num(lo)));
        gaps.extend(RBig::try_from(r.hi).map(|hi| Num(hi) - x));
    }
    let mut edges = vec![];
    for gap in gaps {
        let slope: Option<Vec<Expr>> = letters.iter().map(|x| line(&gap, x)).collect();
        let level = |s: &Vec<Expr>| s.iter().all(|e| e.letters().is_empty());
        if let Some(slope) = slope.filter(level) {
            edges.push(Edge { gap, slope });
        }
    }
    // It may walk right up to a strict limit. The answer then says that it never quite gets there
    let closed = |c: &Expr| match c.head() {
        "Less" => raw("LessEqual", c.args().to_vec()),
        _ => c.clone(),
    };
    let mut walk = Walk {
        f,
        conditions: conditions.iter().map(closed).collect(),
        slopes: letters.iter().map(|x| diff(f, x)).collect(),
        letters,
        from: from.to_vec(),
        edges,
        until,
        doubt: None,
    };
    let mut to = None;
    // A curve takes ever smaller steps, and other means find its lowest place
    for _ in 0..8 {
        walk.doubt = None;
        let Some(next) = walk.step()? else { break };
        walk.from = next.clone();
        to = Some(next);
    }
    Some(Walked {
        to,
        doubt: walk.doubt,
    })
}

impl Walk<'_> {
    fn put(&self, e: &Expr, at: &[Expr]) -> Expr {
        let letters = self.letters.iter().cloned();
        let pairs: Vec<(Expr, Expr)> = letters.zip(at.iter().cloned()).collect();
        e.swap_all(&pairs)
    }

    // Along each letter, straight away from each limit, along the lines where limits meet and down the slope
    fn ways(&self) -> Vec<Vec<Expr>> {
        let n = self.letters.len();
        let mut out: Vec<Vec<Expr>> = vec![];
        let keep = |way: Vec<Expr>, out: &mut Vec<Vec<Expr>>| {
            let first = way.iter().find(|w| !w.is_zero()).cloned();
            if let Some(first) = first {
                let way: Vec<Expr> = way.iter().map(|w| w / &first).collect();
                if !out.contains(&way) {
                    out.push(way);
                }
            }
        };
        for i in 0..n {
            keep((0..n).map(|j| int(i64::from(i == j))).collect(), &mut out);
        }
        for e in &self.edges {
            keep(e.slope.clone(), &mut out);
        }
        let all = out.clone();
        let picks = 1..1u32 << all.len().min(16);
        for pick in picks
            .filter(|p| p.count_ones() as usize == n - 1)
            .take(MOST)
        {
            let some = all.iter().enumerate().filter(|a| pick >> a.0 & 1 == 1);
            let some = some.map(|a| a.1.clone()).collect();
            if let [way] = &null_space(&some, &Facts::default())[..] {
                keep(way.clone(), &mut out);
            }
        }
        let mut real = Real::new(420);
        let at = Point::new();
        let down: Option<Vec<Big>> = self
            .slopes
            .iter()
            .map(|s| real.value(&self.put(s, &self.from), &at))
            .collect();
        let most = down.iter().flatten().map(|v| v.clone().abs());
        if let Some(most) = most.reduce(|a, b| if a > b { a } else { b })
            && size(&most) > isize::MIN / 8
        {
            let part = |v: &Big| Num(RBig::try_from(plain(&(v / &most))).unwrap());
            keep(down.iter().flatten().map(part).collect(), &mut out);
        }
        out
    }

    // The lowest point on any line from here. None where the formula has no value
    fn step(&mut self) -> Option<Option<Vec<Expr>>> {
        let at = Point::new();
        let start = self.put(self.f, &self.from);
        let mut low = settled(&start, &at, 60)?;
        let mut real = Real::new(420);
        let mut out = None;
        for way in self.ways() {
            for way in [way.iter().map(|w| -w).collect(), way] {
                // As far as the first limit in the way. Without one it may go down all the way out
                let limits = self.edges.iter().filter_map(|e| {
                    let toward = along(&e.slope, &way);
                    (sign_of(&toward) == Some(-1)).then(|| -self.put(&e.gap, &self.from) / toward)
                });
                let far = limits.reduce(|a, b| if sign_of(&(&a - &b)) == Some(1) { b } else { a });
                let (far, share, count) = match far {
                    Some(t) => (t, ratio(1, 2), 30),
                    None => (Num(ten(300)), ratio(1, 1000), 102),
                };
                if sign_of(&far) != Some(1) {
                    continue;
                }
                let slope = along(&self.slopes, &way);
                let falls = settled(&self.put(&slope, &self.from), &at, 10);
                let falls = falls.is_some_and(|v| is_neg(&v));
                let mut seen = false;
                let mut t = far;
                for k in 0..count {
                    if Instant::now() > self.until {
                        self.doubt = Some(CUT_SHORT);
                        return Some(out);
                    }
                    let p: Vec<Expr> = self
                        .from
                        .iter()
                        .zip(&way)
                        .map(|(x, w)| simplify(&(x + w * &t), &Facts::default()))
                        .collect();
                    t = t * &share;
                    let fits = |c: &Expr| real.holds(&self.put(c, &p), &at) == Some(true);
                    if !self.conditions.iter().all(fits) {
                        continue;
                    }
                    let e = self.put(self.f, &p);
                    let Some(v) = real.value(&e, &at) else {
                        continue;
                    };
                    let gap = &low - &v;
                    // The value at the start is good to 60 digits
                    let lower = if size(&gap) > real.slack.max(size(&low) - 190) {
                        !is_neg(&gap)
                    } else {
                        // Tanh[1000] is above Tanh[500], but only far more digits show it
                        let look = out.is_none() && !seen && (k == 0 || falls);
                        let gap = look.then(|| sign_of(&(e - &start)));
                        if gap == Some(None) {
                            self.doubt = Some(LEVEL);
                        }
                        gap == Some(Some(-1))
                    };
                    if lower {
                        seen = true;
                        out = Some(p);
                        low = v;
                    }
                }
            }
        }
        Some(out)
    }
}
