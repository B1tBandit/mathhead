use super::{
    HELP,
    parse::parse,
    real::{Point, Real, size},
    work_out,
};
use std::{
    fs,
    process::Command,
    sync::{
        Mutex,
        atomic::{AtomicUsize, Ordering},
    },
    thread,
};

fn cases() -> Vec<&'static str> {
    include_str!("cases.txt")
        .lines()
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .collect()
}

// What is wrong with the answer to this line, if anything
fn problem(line: &str) -> Option<String> {
    let line = line.replace('⏎', "\n");
    let (question, rest) = line.split_once(" => ")?;
    let (want, note) = rest.split_once(" ## ").unwrap_or((rest, ""));
    let (got, notes) = match work_out(question.into(), 20.0) {
        Ok(a) if a.trouble.is_empty() => (a.text, a.notes.join("\n")),
        Ok(a) => (format!("! {}", a.trouble.join("\n")), String::new()),
        Err(e) => (format!("! {e}"), String::new()),
    };
    let right = match (want.strip_prefix("! "), want.strip_suffix("...")) {
        (Some(error), _) => got.starts_with("! ") && got.contains(error),
        (_, Some(start)) => got.starts_with(start),
        _ => got == want,
    };
    if right && notes.contains(note) {
        return None;
    }
    Some(format!(
        "{question}\n  want {rest}\n  got  {got}\n       {notes}"
    ))
}

#[test]
fn every_example_in_the_help_works() {
    let mut count = 0;
    for line in HELP.lines().filter(|l| l.starts_with("  ")) {
        let (question, _) = line.trim_start().split_once("   ").unwrap();
        let out = work_out(question.into(), 20.0);
        assert!(out.is_ok_and(|a| a.trouble.is_empty()), "{question}");
        count += 1;
    }
    assert!(count > 9);
}

#[test]
fn every_case_has_its_answer() {
    let lines = cases();
    assert!(lines.len() > 600, "cases.txt was not read");
    let next = AtomicUsize::new(0);
    let wrong = Mutex::new(vec![]);
    thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| {
                while let Some(line) = lines.get(next.fetch_add(1, Ordering::Relaxed)) {
                    if let Some(p) = problem(line) {
                        wrong.lock().unwrap().push(p);
                    }
                }
            });
        }
    });
    let wrong = wrong.into_inner().unwrap();
    assert!(
        wrong.is_empty(),
        "{} wrong\n\n{}",
        wrong.len(),
        wrong.join("\n\n")
    );
}

// Every number says how far off it can be. Four times the digits have to agree with that
#[test]
fn no_number_is_further_off_than_it_says() {
    let forms = [
        "Sin[#]",
        "Cos[#]",
        "Tan[#]",
        "ArcTan[#]",
        "ArcSin[#/9]",
        "ArcCos[#/9]",
        "Exp[#]",
        "Log[Abs[#]]",
        "Sinh[#]",
        "Cosh[#]",
        "Tanh[#]",
        "ArcSinh[#]",
        "ArcCosh[1 + #^2]",
        "ArcTanh[#/9]",
        "Erf[#]",
        "Gamma[#]",
        "Zeta[1 + #^2]",
        "Sqrt[Abs[#]]",
        "1/#",
        "(#)^7",
        "(#)^-3",
        "Abs[#]^(2/3)",
        "2^#",
        "Mod[#, 7/11]",
        "ArcTan[#, -1/3]",
        "Max[#, 1/7] - Min[#, 1/7]",
        "(1 + #)^9 - #^9",
        "# - Sin[#]",
        "Sin[#]^2 + Cos[#]^2 - 1 + #/10^20",
    ];
    let places = [
        "1/3",
        "-7/5",
        "22/7",
        "3 + 10^-25",
        "1 - 10^-30",
        "10^-40",
        "Pi",
        "-Sqrt[5]",
        "E^2",
        "Log[2]/10^9",
        "17/2",
    ];
    let mut count = 0;
    for form in forms {
        for place in places {
            for text in [
                form.replace('#', &format!("({place})")),
                form.replace('#', &format!("Sin[{place}]")),
            ] {
                let e = parse(&text).unwrap();
                let (mut rough, mut fine) = (Real::new(200), Real::new(800));
                let (Some(a), Some(b)) = (
                    rough.value(&e, &Point::new()),
                    fine.value(&e, &Point::new()),
                ) else {
                    continue;
                };
                assert!(size(&(a - b)) <= rough.slack, "{text}");
                count += 1;
            }
        }
    }
    assert!(count > 500, "{count}");
}

// Builds the code with its own tests and runs them. Gives what went wrong
fn build_and_run(code: &str) -> Result<(), String> {
    let folder = tempfile::tempdir().unwrap();
    let file = folder.path().join("formula.rs");
    let exe = folder.path().join("formula.exe");
    fs::write(&file, code).unwrap();
    let made = Command::new("rustc")
        .args(["--edition", "2024", "--test", "-D", "warnings", "-o"])
        .args([&exe, &file])
        .output()
        .unwrap();
    if !made.status.success() {
        return Err(String::from_utf8_lossy(&made.stderr).into_owned());
    }
    let ran = Command::new(&exe).output().unwrap();
    if ran.status.success() {
        Ok(())
    } else {
        Err(String::from_utf8_lossy(&ran.stdout).into_owned())
    }
}

#[test]
fn shared_expressions_stay_inside_their_branches() {
    for limit in [0, 1] {
        let text =
            format!(r#"Rust["branch",{{If[x>0,Log[x],0],If[x>{limit},Log[x]+1,1]}},{{x,-1,2}}]"#);
        let code = work_out(text, 5.0).unwrap().text;
        assert!(!code.contains("= x.ln();"));
        build_and_run(&code).unwrap();
    }
}

#[test]
fn every_output_needs_a_representable_reference() {
    let text = r#"Rust["fade",{Exp[-x],Exp[-2x]},{x,400,800}]"#;
    let error = work_out(text.into(), 5.0).err().unwrap();
    assert!(error.to_string().contains("round to zero"));
}

#[test]
fn range_checks_follow_the_written_steps() {
    let mut missed = vec![];
    for args in [
        r#"x/(3 y),"f32",{x,1,2},{y,2*10^38,3*10^38}"#,
        r#"x^-2,"f32",{x,10^20,2*10^20}"#,
        "x^-2,{x,10^155,2*10^155}",
        r#"Log[1+10^-10-x],"f32",{x,0,1}"#,
        r#"ArcTanh[x/(1+10^-10)],"f32",{x,0,1}"#,
        r#"Max[0,Log[1+10^-10-x]],"f32",{x,0,1}"#,
    ] {
        let text = format!(r#"Rust["check",{args}]"#);
        if !work_out(text, 5.0).is_err_and(|e| e.to_string().contains("a step on the way")) {
            missed.push(args);
        }
    }
    assert!(missed.is_empty(), "{missed:?}");
}

#[test]
fn gamma_avoids_a_stack_frame_per_negative_integer() {
    for (input, expected) in [
        ("2^-1000", "1.0715086071862673209*^301"),
        ("-1000000-1/3", "-4.3896755916531903268/10^5565711"),
    ] {
        let answer = work_out(format!("N[Gamma[{input}],20]"), 5.0).unwrap();
        assert_eq!(answer.text, expected);
    }
}

#[test]
fn zeta_bounds_include_the_error_next_to_one() {
    use super::expr::{Num, raw};
    use dashu::rational::RBig;
    let n = RBig::ONE + RBig::from_parts(1.into(), dashu::integer::UBig::ONE << 100);
    let expected = RBig::from_str_decimal("1267650600228229401496703205376.5772156649015328606065120900824598726159420224852974858276593505").unwrap();
    let e = raw("Zeta", vec![Num(n)]);
    let mut real = Real::new(200);
    let got = real.value(&e, &Point::new()).unwrap();
    let difference = size(&(got - Real::new(400).num(&expected)));
    assert!(difference <= real.slack, "{difference} > {}", real.slack);
}

#[test]
fn remainder_bounds_include_wrapping_and_subtraction() {
    use super::expr::{raw, sym};
    let e = raw("Mod", vec![sym("x"), sym("y")]);
    let real = Real::new(800);
    let tiny = real.whole_power(&real.int(2), -400).unwrap();
    for (x, y) in [(-tiny.clone(), real.int(1)), (tiny, real.int(-1))] {
        let point = Point::from([
            ("x".into(), x.clone().with_precision(200).value()),
            ("y".into(), y.clone().with_precision(200).value()),
        ]);
        let mut rough = Real::new(200);
        let got = rough.value(&e, &point).unwrap();
        assert!(size(&(got - (x + y))) <= rough.slack);
    }
}

#[test]
fn range_checks_compare_the_rounded_sides_of_guards() {
    for args in [
        r#"If[x+10^8==10^8,1/(x-1),0],"f32",{x,0,2}"#,
        r#"If[x==1+10^-10,1/(x-1),0],"f32",{x,0,1}"#,
        "If[1+x==1,1/(x-10^-17),0],{x,10^-17,1}",
    ] {
        let text = format!(r#"Rust["guard",{args}]"#);
        assert!(
            work_out(text, 5.0).is_err_and(|e| e.to_string().contains("no finite value")
                || e.to_string().contains("a step on the way")),
            "{args}"
        );
    }
}

#[test]
fn memory_limit_exits_even_if_stderr_fails() {
    const CHILD: &str = "MATHHEAD_TEST_MEMORY_LIMIT";
    if std::env::var_os(CHILD).is_some() {
        super::limits::limit_memory();
        let _ = Vec::<u8>::new().try_reserve_exact(5 << 30);
        panic!("The memory limit was ignored");
    }
    let exe = std::env::current_exe().unwrap();
    let read_only = fs::File::open(&exe).unwrap();
    let result = Command::new(&exe)
        .args([
            "--exact",
            "tests::memory_limit_exits_even_if_stderr_fails",
            "--nocapture",
        ])
        .env(CHILD, "1")
        .stderr(read_only)
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(1));
}

#[test]
fn small_nonzero_differences_choose_the_right_branch() {
    let text = r#"Rust["near",If[x==2^-500,3,5],{x,0,1}]"#;
    let code = work_out(text.into(), 5.0).unwrap().text;
    assert!(code.contains("([0.0], [5.0])"));
    build_and_run(&code).unwrap();
}

#[test]
fn rounding_across_a_jump_is_part_of_the_error() {
    // At 200 bits Cos[2^-200] rounds up to 1. At 800 bits the gap is visible.
    for text in [
        "Floor[Cos[2^-200]]",
        "Ceiling[Cosh[2^-200]]",
        "Sign[Cos[2^-200]-1]",
        "UnitStep[Cos[2^-200]-1]",
        "ArcTan[-1,Cos[2^-200]-1]",
        "If[Cos[2^-200]==1,3,5]",
        "10^40 Floor[Cos[2^-200]]",
    ] {
        let e = parse(text).unwrap();
        let mut rough = Real::new(200);
        let precise = Real::new(800).value(&e, &Point::new()).unwrap();
        if let Some(got) = rough.value(&e, &Point::new()) {
            assert!(size(&(got - precise)) <= rough.slack, "{text}");
        }
    }
}

#[test]
fn rounded_choices_must_match_the_reference_rows() {
    let text = r#"Rust["turn",If[x>=0,ArcTan[-1,-x],0],{x,-1,1}]"#;
    build_and_run(&work_out(text.into(), 5.0).unwrap().text).unwrap();
    for args in [
        "If[x==1/3,0,1/(x-1/3)],{x,0,1}",
        "If[x==1/10,42,7],{x,1/10,1}",
        r#"If[x==1/10,42,7],"f32",{x,1/10,1}"#,
    ] {
        let text = format!(r#"Rust["choice",{args}]"#);
        let result = work_out(text, 5.0);
        match result {
            Ok(answer) => build_and_run(&answer.text).unwrap(),
            Err(error) => assert!(error.to_string().contains("branch"), "{args}: {error}"),
        }
    }
}

#[test]
fn written_rust_matches_the_formula() {
    let mut code = String::new();
    let mut count = 0;
    for line in cases() {
        let (question, answer) = line.split_once(" => ").unwrap();
        if question.contains("Rust[") && !answer.starts_with('!') {
            let out = work_out(question.into(), 20.0).unwrap();
            code += &format!("{}\n{}\n", out.text, out.notes.join("\n"));
            count += 1;
        }
    }
    assert!(count > 14);
    build_and_run(&code).unwrap_or_else(|e| panic!("{e}"));
}

#[test]
fn the_written_test_catches_a_wrong_formula_and_lost_digits() {
    let rust = |text: &str| work_out(text.into(), 20.0).unwrap().text;
    let right = rust(r#"Rust["product", a (b+1), {a,-2,2}, {b,-2,2}]"#);
    let broken = right.replace("a * (b + 1.0)", "a * b + 1.0");
    assert_ne!(right, broken);
    assert!(build_and_run(&broken).is_err());
    // 1 - Cos[x] loses its digits near 0
    let lossy = rust(r#"Rust["drop", 1-Cos[a], {a,10^-9,10^-7}]"#);
    assert!(build_and_run(&lossy).is_err());
}

#[test]
fn atan2_treats_both_zeros_as_the_same_real_number() {
    let mut code = work_out(r#"Rust["angle",ArcTan[-1,x],{x,-1,1}]"#.into(), 1.0)
        .unwrap()
        .text;
    code.push_str(
        "\n#[test] fn negative_zero() { assert_eq!(angle(-0.0), std::f64::consts::PI); }\n",
    );
    build_and_run(&code).unwrap_or_else(|e| panic!("{e}"));
}

#[test]
fn a_huge_question_ends_in_a_plain_error() {
    for text in ["(".repeat(200_000), "-".repeat(200_000) + "x"] {
        let error = work_out(text, 1.0).err().unwrap();
        assert_eq!(error.to_string(), "The question is too long");
    }
}

#[test]
fn only_one_question_can_be_given() {
    let file = tempfile::NamedTempFile::new().unwrap();
    fs::write(file.path(), "42").unwrap();
    let path = file.path().to_str().unwrap();
    for args in [
        vec!["1", "--file", path],
        vec!["--file", path, "--file", path],
    ] {
        let err = super::run(args.into_iter().map(String::from).collect()).unwrap_err();
        assert!(err.to_string().contains("one question"));
    }
}

#[test]
fn an_unknown_option_is_not_a_question() {
    for args in [vec!["--nonsense"], vec!["--time", "60", "x"]] {
        let err = super::run(args.into_iter().map(String::from).collect()).unwrap_err();
        assert!(err.to_string().contains("Unknown option"));
    }
}
