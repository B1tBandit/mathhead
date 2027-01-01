use super::{
    calculus::one_turn,
    eval::{Machine, domain, flat_and, join, letter_list, plain_number, uncovered},
    expr::{Expr, Name, Num, Sym, int, list, negate, raw, truth},
    gaps::{fails_by_gap, gaps, loses_domain, may_dip, never, patchy},
    real::{Point, Real, plain, settled},
    reduce::{self, exact_sign},
    search::{Answer, cases, ends, exists},
    simplify::{Facts, settle_on, short, show_point},
    turns::Turns,
};
use anyhow::{Result, anyhow, bail, ensure};
use dashu::rational::RBig;
use std::time::{Duration, Instant};

// Does a condition hold everywhere?
pub enum Settled {
    Always(String),
    // It fails here
    Fails(Vec<(Name, RBig)>),
    // Nothing decided. It comes closest to failing near here
    Unsure(Vec<(Name, f64)>, String),
}

fn show(at: &[(Name, f64)]) -> String {
    let parts: Vec<String> = at
        .iter()
        .map(|(n, x)| format!("{n} = {}", short(*x)))
        .collect();
    parts.join(", ")
}

// Every digit. Near a pole a rounded point can land on the other side
fn show_all(at: &[(Name, RBig)]) -> String {
    if at.is_empty() {
        return "every point".into();
    }
    let parts: Vec<String> = at.iter().map(|(n, x)| format!("{n} = {x}")).collect();
    parts.join(", ")
}

// A rough point worked out until it fits every condition to 90 digits
fn pin(e: &Expr, at: &[(Name, f64)]) -> Option<Point> {
    let mut real = Real::new(400);
    for case in cases(e).ok()? {
        let mut zero = vec![];
        for c in &case {
            if c.is("Equal") {
                zero.push(&c.args()[0] - &c.args()[1]);
            }
        }
        let mut p: Point = at
            .iter()
            .map(|(n, x)| (n.clone(), real.float(*x)))
            .collect();
        if !zero.is_empty()
            && settle_on(&zero, &mut p, &mut real)
            && case.iter().all(|c| real.holds(c, &p) == Some(true))
        {
            return Some(p);
        }
    }
    None
}

// The places where the slope turns say on which side of its limit a claim stays, even one that touches it
fn by_slopes(e: &Expr, x: &Name, facts: &Facts, until: Instant) -> Option<Settled> {
    if !(e.is("Less") || e.is("LessEqual")) || !facts.zero.is_empty() || !facts.not_zero.is_empty()
    {
        return None;
    }
    let letter = Sym(x.clone());
    let ends = ends(&facts.above, &letter)?;
    let gap = &e.args()[1] - &e.args()[0];
    let turns = Turns::new(x, [0, 1].map(|i| ends[i].as_ref().map(|e| &e.0)), until);
    if !turns.covers(&gap) {
        return None;
    }
    let found = turns.signs(&gap, 9)?;
    if let Some(i) = found.signs.iter().position(|s| *s < 0) {
        let at = turns.inside(&found, i)?;
        let place = Point::from([(x.clone(), Real::new(400).float(at))]);
        let fails = Real::new(400).holds(e, &place) == Some(false);
        let exact = RBig::try_from(at).ok()?;
        return fails.then(|| Settled::Fails(vec![(x.clone(), exact)]));
    }
    // Meeting the limit is only fine where that place is left out, or when equal is allowed
    let meets = |end: &(Expr, bool)| !end.1 && exact_sign(&gap.swap(&letter, &end.0)) != Some(1);
    if e.is("Less") {
        // A place that only just fails can be shown when it is a plain number
        let mut places: Vec<f64> = found.cuts.iter().map(|c| plain(&c.at)).collect();
        for end in ends.iter().flatten().filter(|end| meets(end)) {
            places.push(plain(&settled(&end.0, &Point::new(), 20)?));
        }
        for at in places {
            let mut real = Real::new(400);
            let place = Point::from([(x.clone(), real.float(at))]);
            let inside = facts
                .condition()
                .iter()
                .all(|c| real.holds(c, &place) == Some(true));
            if inside && real.holds(e, &place) == Some(false) {
                return Some(Settled::Fails(vec![(x.clone(), RBig::try_from(at).ok()?)]));
            }
        }
        if found.rests || !found.cuts.is_empty() || ends.iter().flatten().any(meets) {
            return None;
        }
    }
    Some(Settled::Always(
        "Proven: every place where its slope turns was found, and none of them is past the limit."
            .into(),
    ))
}

impl Machine {
    pub fn settle(&self, e: &Expr, facts: &Facts, seconds: f64) -> Settled {
        let mut parts = facts.condition();
        parts.push(e.clone());
        let mut letters = e.letters();
        for p in &parts {
            letters.extend(p.letters());
        }
        let one = if letters.len() == 1 {
            letters.first().cloned()
        } else {
            None
        };
        if let Some(x) = &one {
            let mut all: Vec<Expr> = facts.condition().iter().map(negate).collect();
            all.push(e.clone());
            if reduce::always(&raw("Or", all), &Sym(x.clone())) == Some(true) {
                return Settled::Always(
                    "Proven: an exact count of the roots covers every value.".into(),
                );
            }
        }
        if e.is("Less") || e.is("LessEqual") {
            let s = facts.sign(&(&e.args()[1] - &e.args()[0]));
            if s.0 > 0 || s.0 == 0 && e.is("LessEqual") {
                return Settled::Always("Proven: every part has a known sign.".into());
            }
        }
        let not = negate(e);
        // Most claims settle at once. One that touches its limit never does, so try its slopes before a long search
        let quick = if one.is_some() {
            seconds.min(0.2)
        } else {
            seconds
        };
        let mut found = exists(&not, facts, quick);
        if let (Ok(Answer::Unsure(_)), Some(x)) = (&found, &one) {
            let until = Instant::now() + Duration::from_secs_f64(seconds);
            if let Some(known) = by_slopes(e, x, facts, until) {
                return known;
            }
            found = exists(&not, facts, seconds);
        }
        match found {
            Ok(Answer::No(how)) => Settled::Always(format!("Proven: {how}.")),
            Ok(Answer::Yes(at)) => Settled::Fails(at),
            Ok(Answer::Unsure(at)) => Settled::Unsure(at, String::new()),
            Err(e) => Settled::Unsure(vec![], e.to_string()),
        }
    }

    // ForAll and Exists give way to a condition on the letters that are left
    fn without_quantifiers(&mut self, e: &Expr, facts: &Facts) -> Result<Expr> {
        if !e.has_head(&["ForAll", "Exists"]) {
            return Ok(e.clone());
        }
        if !e.is("ForAll") && !e.is("Exists") {
            let mut out = vec![];
            for a in e.args() {
                out.push(self.without_quantifiers(a, facts)?);
            }
            return self.apply(e.head(), out);
        }
        let every = e.is("ForAll");
        let args = e.args();
        let bound = letter_list(&args[0]);
        let mut body = args[args.len() - 1].clone();
        if args.len() == 3 {
            body = if every {
                join("Or", vec![negate(&args[1]), body])
            } else {
                join("And", vec![args[1].clone(), body])
            };
        }
        let body = self.without_quantifiers(&body, facts)?;
        let free: Vec<Expr> = body
            .letters()
            .into_iter()
            .map(Sym)
            .filter(|l| !bound.contains(l))
            .collect();
        if free.is_empty() {
            return self.sentence(&body, every, facts).map(truth);
        }
        if let ([x], [a]) = (&bound[..], &free[..])
            && let Some(out) = reduce::over_all(&body, x, a, every)
        {
            self.say("Reduce: Proven: exact root counts.".into());
            return Ok(out);
        }
        if let [x] = &bound[..] {
            let out = if every {
                reduce::curve(&body, x, facts)
            } else {
                reduce::curve(&negate(&body), x, facts).map(|e| negate(&e))
            };
            if let Some(out) = out {
                self.say("Reduce: Proven: from the discriminant of the quadratic.".into());
                return Ok(out);
            }
        }
        Err(uncovered("This kind of condition with letters left over"))
    }

    // Where a part of the claim has no value although the facts allow it. None if every part always has one
    pub fn no_value(&self, claim: &Expr, facts: &Facts, seconds: f64) -> Result<Option<String>> {
        let miss = fails_by_gap(claim)
            .ok_or_else(|| anyhow!("it is not known where every part has a value"))?;
        let mut open = if miss.is("Or") {
            miss.args().to_vec()
        } else {
            vec![miss]
        };
        open.retain(|g| !never(g, facts));
        self.place(join("Or", open), facts, seconds)
    }

    // What has to hold for every part of e to have a value. True when the facts already see to that.
    // None when a function in it is not known here
    pub fn needs(&self, e: &Expr, facts: &Facts) -> Option<Expr> {
        let mut open = gaps(e)?;
        open.retain(|g| !never(g, facts));
        // x y <= 0 says nothing new next to x <= 0 and y <= 0
        for i in (0..open.len()).rev() {
            let mut rest = facts.clone();
            for g in open.iter().enumerate().filter(|(j, _)| *j != i) {
                rest.learn(&negate(g.1));
            }
            if never(&open[i], &rest) {
                open.remove(i);
            }
        }
        let any = join("Or", open);
        if any.is_sym("False") {
            return Some(truth(true));
        }
        let mut all = facts.condition();
        all.push(any.clone());
        let full = join("And", all);
        // A gap that turns up next to a few places at random does not need a long search
        let near = |seed| {
            let at = facts.sample(&full.letters(), seed)?;
            let at: Vec<(Name, f64)> = at.iter().map(|(n, v)| (n.clone(), plain(v))).collect();
            pin(&full, &at)
        };
        let seconds = self.seconds.min(1.0);
        if (1..=4).find_map(near).is_none()
            && matches!(self.place(any.clone(), facts, seconds), Ok(None))
        {
            return Some(truth(true));
        }
        let short = match any.letters().into_iter().collect::<Vec<_>>().as_slice() {
            [x] => reduce::ranges(&any, &Sym(x.clone())),
            _ => None,
        };
        Some(negate(&short.unwrap_or(any)))
    }

    // Where a condition holds, as a range or one point. None if it never does
    pub fn place(&self, miss: Expr, facts: &Facts, seconds: f64) -> Result<Option<String>> {
        let mut all = facts.condition();
        all.push(miss.clone());
        let full = join("And", all);
        let letters: Vec<Name> = full.letters().into_iter().collect();
        if let [x] = &letters[..] {
            let found = reduce::ranges(&full, &Sym(x.clone()))
                .or_else(|| reduce::curved(&full, x).ok().map(|f| f.0));
            if let Some(out) = found {
                return Ok((!out.is_sym("False")).then(|| format!("where {out}")));
            }
        }
        match exists(&miss, facts, seconds)? {
            Answer::No(_) => Ok(None),
            Answer::Yes(at) => Ok(Some(format!("at {}", show_all(&at)))),
            Answer::Unsure(at) => match pin(&full, &at) {
                Some(p) => Ok(Some(format!("at {}", show_point(&p)))),
                None => bail!(
                    "whether every part has a value near {} was not settled",
                    show(&at)
                ),
            },
        }
    }

    fn sentence(&mut self, body: &Expr, every: bool, given: &Facts) -> Result<bool> {
        if body.is_sym("True") || body.is_sym("False") {
            return Ok(body.is_sym("True"));
        }
        let word = if every { "ForAll" } else { "Exists" };
        let mut turn = given.clone();
        one_turn(body, given).iter().for_each(|c| turn.learn(c));
        let given = &turn;
        // Limits that sit in front of the claim keep the search small
        let mut facts = given.clone();
        let mut claim = if every { body.clone() } else { negate(body) };
        let mut limits = vec![];
        if claim.is("Or") {
            let mut rest = vec![];
            for p in claim.args() {
                let not = negate(p);
                if not.is("Less") || not.is("LessEqual") {
                    limits.push(not);
                } else if not.is("And") {
                    flat_and(&not, &mut limits);
                } else {
                    rest.push(p.clone());
                }
            }
            // The last part is the claim itself
            if rest.is_empty() {
                let last = claim.args().last().unwrap().clone();
                let not = negate(&last);
                limits.retain(|l| *l != not);
                rest.push(last);
            }
            // Facts keep only the difference. A shared pole can disappear from it.
            let plain_limit = |l: &Expr| {
                (l.is("Less") || l.is("LessEqual"))
                    && !loses_domain(l, &(&l.args()[1] - &l.args()[0]))
            };
            if rest.len() == 1 && limits.iter().all(plain_limit) {
                limits.iter().for_each(|l| facts.learn(l));
                claim = rest.pop().unwrap();
            } else {
                limits.clear();
            }
        }
        match self.settle(&claim, &facts, self.seconds) {
            Settled::Always(how) => {
                let clear = |e: &Expr, facts: &Facts| {
                    gaps(e).is_some_and(|g| g.iter().all(|g| never(g, facts)))
                };
                if every && !(clear(&claim, &facts) && limits.iter().all(|l| clear(l, given))) {
                    let place = self.no_value(body, given, self.seconds).map_err(|e| {
                        anyhow!("{word}: it holds wherever every part has a value, but {e}")
                    })?;
                    if let Some(place) = place {
                        self.say(format!(
                            "{word}: Proven false. It holds wherever every part has a value, but one has none {place}. If that cannot come up, leave it out of the range."
                        ));
                        return Ok(false);
                    }
                }
                let result = if every {
                    "No counterexample exists."
                } else {
                    "No point fits."
                };
                self.say(format!("{word}: {how} {result}"));
                Ok(every)
            }
            Settled::Fails(at) => {
                self.say(if every {
                    format!("{word}: Proven false. It fails at {}.", show_all(&at))
                } else {
                    format!("{word}: Proven. It holds at {}.", show_all(&at))
                });
                Ok(!every)
            }
            Settled::Unsure(_, why) if !why.is_empty() => bail!("{word}: {why}"),
            Settled::Unsure(at, _) => {
                if every && let Ok(Some(place)) = self.no_value(body, given, self.seconds) {
                    self.say(format!(
                        "{word}: Proven false. A part has no value {place}. Whether it holds everywhere else was not settled. It is closest to failing near {}.",
                        show(&at)
                    ));
                    return Ok(false);
                }
                let mut left = String::new();
                if claim.is("Less") || claim.is("LessEqual") {
                    let gap = &claim.args()[1] - &claim.args()[0];
                    if let Some(v) = super::search::value_at(&gap, &at) {
                        left = format!(" There the two sides differ by {}.", short(v));
                    }
                }
                bail!(
                    "{word}: not settled. It is closest to failing near {}.{left} If it may touch its limit there, allow a small margin such as 10^-9. Otherwise use --seconds 60 or a smaller range",
                    show(&at)
                )
            }
        }
    }

    pub fn quantified(&mut self, head: &str, args: &[Expr]) -> Option<Result<Expr>> {
        Some(match head {
            "ForAll" | "Exists" if args.len() >= 2 => Ok(raw(head, args.to_vec())),
            "Resolve" => self.reduce(args, args.get(1)),
            "Reduce" => self.reduce(args, args.get(2)),
            "FindInstance" => self.find_instance(args),
            _ => return None,
        })
    }

    fn reduce(&mut self, args: &[Expr], of: Option<&Expr>) -> Result<Expr> {
        domain(of)?;
        let facts = self.facts.clone();
        let had = args[0].has_head(&["ForAll", "Exists"]);
        let mut flat = vec![];
        flat_and(&args[0], &mut flat);
        let e = self.without_quantifiers(&join("And", flat), &facts)?;
        if e.is_sym("True") || e.is_sym("False") {
            return Ok(e);
        }
        let mut all = facts.condition();
        all.push(e.clone());
        let full = join("And", all);
        let letters: Vec<Name> = full.letters().into_iter().collect();
        if let [x] = &letters[..] {
            let letter = Sym(x.clone());
            let known = facts.with(&full);
            if let Some(why) = patchy(&full, &|p| may_dip(p, &known)) {
                bail!("Reduce: {why}");
            }
            if let Some(out) = reduce::ranges(&full, &letter) {
                self.say("Reduce: Proven: exact root counts.".into());
                return Ok(out);
            }
            let (out, proven) = reduce::curved(&full, x).map_err(|e| anyhow!("Reduce: {e}"))?;
            self.rounded |= !proven;
            self.say(if proven {
                "Reduce: Proven: every crossing was found, and each named limit is exact.".into()
            } else {
                "Reduce: every crossing was found. The limits match to 50 digits or more, and one without a short name is rounded.".into()
            });
            return Ok(out);
        }
        if had {
            return Ok(e);
        }
        Err(uncovered("Reduce with several letters"))
    }

    fn find_instance(&mut self, args: &[Expr]) -> Result<Expr> {
        domain(args.get(2))?;
        let facts = self.facts.clone();
        let vars = letter_list(&args[1]);
        let mut parts = vec![];
        flat_and(&args[0], &mut parts);
        let e = self.without_quantifiers(&join("And", parts.clone()), &facts)?;
        let extra: Vec<Name> = e
            .letters()
            .into_iter()
            .filter(|l| !vars.contains(&Sym(l.clone())))
            .collect();
        ensure!(
            extra.is_empty(),
            "Give {} a number first, or list it among the letters",
            extra[0]
        );
        let rules = |at: &dyn Fn(&Name) -> Option<Expr>| {
            let each = vars.iter().map(|v| {
                let x = match v {
                    Sym(s) => at(s),
                    _ => None,
                };
                raw("Rule", vec![v.clone(), x.unwrap_or(int(0))])
            });
            list(vec![list(each.collect())])
        };
        match exists(&e, &facts, self.seconds)? {
            Answer::No(how) => {
                self.say(format!("FindInstance: Proven: {how}, and no point fits."));
                Ok(list(vec![]))
            }
            Answer::Yes(at) => {
                self.decimals = true;
                self.rounded = false;
                self.say("FindInstance: Proven: the point was put back in and fits.".into());
                Ok(rules(&|n| {
                    Some(Num(at.iter().find(|a| a.0 == *n)?.1.clone()))
                }))
            }
            Answer::Unsure(at) => {
                let mut all = facts.condition();
                all.push(e.clone());
                if let Some(p) = pin(&join("And", all), &at) {
                    self.rounded = true;
                    self.say(
                        "FindInstance: the point fits to 90 digits. It is shown rounded.".into(),
                    );
                    return Ok(rules(&|n| plain_number(p.get(n)?, 20)));
                }
                bail!(
                    "FindInstance: not settled. The closest point found is {}. Use --seconds 60 or a smaller range",
                    show(&at)
                )
            }
        }
    }
}
