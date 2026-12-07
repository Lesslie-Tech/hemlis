use std::{collections::BTreeSet, env};

/// A run allocates a lot of fresh heap from every core at once. With glibc's default heap growth
/// step that memory arrives in small pieces, backed by regular pages, and the threads spend much
/// of their time contending on page faults. Growing the heap in large steps lets the kernel back
/// it with transparent huge pages instead, which cuts the number of faults by orders of magnitude.
/// That only happens when the system has transparent huge pages enabled for all mappings
/// (`always`); otherwise this is harmless but does nothing.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn tune_malloc() {
    unsafe extern "C" {
        fn mallopt(param: i32, value: i32) -> i32;
    }
    const M_TOP_PAD: i32 = -2;
    // Best effort: a failure only means the default behaviour.
    unsafe { mallopt(M_TOP_PAD, 64 << 20) };
}

#[cfg(not(all(target_os = "linux", target_env = "gnu")))]
fn tune_malloc() {}

use hemlis_lib::review::{self, ReviewOptions};
use hemlis_lib::{list_warnings, parse_and_resolve_names, parse_modules, version, Flag as LibFlag};

#[derive(Debug, Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
enum Flag {
    Resolve,
    Parse,
    Version,
    Warnings,
    Review,
}

/// Options that take a value in the following argument.
#[derive(Debug, Clone, Copy)]
enum Pending {
    Config,
    Rule,
    BeamEdges,
}

const USAGE: &str = "\
Usage: hemlis [OPTIONS] <FILES>...

Options:
  -f, --format          Format files and print the result
  -w, --write           With -f: write formatted output back to the files
  -c, --check           With -f: check formatting without changing files
      --ignore-missing  With -f -c: ignore files that don't exist
  -r, --resolve         Parse and resolve names across modules
  -p, --parse           Parse only (default)
  -W, --warnings        List style warnings for the files
  -t, --tokens          Dump tokens
  -a, --tree            Dump the syntax tree
  -n, --names           Dump name usages
  -e, --exports         Dump exports
  -i, --imports         Dump imports
  -x, --xx              Dump resolved names
  -v, --version         Print version
  -h, --help            Print this help

Review (--review):
      --review              Run the review rules on the files
      --config <FILE>       Config file (default: hemlis-review.json in the current directory)
      --rule <RULE>         Only run this rule (repeatable)
      --module-rules-only   Only run the per-module rules
      --json                Output findings as JSON
      --beam-edges <FILE>   Xref edge file, overrides the rule's `beam-edges` option
      --update-baseline     Update the baseline of suppressed findings
      --no-baseline         Report everything, ignoring the baseline
      --fix                 Apply fixes for reported findings and report the rest
      --list-rules          List the available rules

Use `-` as a file to read from stdin, and `--` to end option parsing.
";

fn main() {
    tune_malloc();
    if env::args().len() == 1 {
        print!("{USAGE}");
        return;
    }
    let mut flags = BTreeSet::new();
    let mut lib_flags = BTreeSet::new();
    let mut review = ReviewOptions::default();
    let mut files = Vec::new();
    let mut parsing_options = true;
    let mut pending: Option<Pending> = None;
    for arg in env::args().skip(1) {
        if let Some(p) = pending.take() {
            match p {
                Pending::Config => review.config = Some(arg),
                Pending::Rule => review.rules.push(arg),
                Pending::BeamEdges => review.beam_edges = Some(arg),
            }
            continue;
        }
        if arg == "--" {
            parsing_options = true;
            continue;
        }
        if parsing_options && arg.starts_with("-") && arg != "-" {
            match arg.as_ref() {
                "-t" | "--tokens" => lib_flags.insert(LibFlag::Tokens),
                "-a" | "--tree" => lib_flags.insert(LibFlag::Tree),
                "-n" | "--names" => lib_flags.insert(LibFlag::Usages),
                "-e" | "--exports" => lib_flags.insert(LibFlag::Exports),
                "-i" | "--imports" => lib_flags.insert(LibFlag::Imports),
                "-x" | "--xx" => lib_flags.insert(LibFlag::Resolved),
                "-f" | "--format" => lib_flags.insert(LibFlag::Format),
                "-w" | "--write" => lib_flags.insert(LibFlag::Write),
                "-c" | "--check" => lib_flags.insert(LibFlag::Check),
                "--ignore-missing" => lib_flags.insert(LibFlag::IgnoreMissing),
                "-r" | "--resolve" => flags.insert(Flag::Resolve),
                "-p" | "--parse" => flags.insert(Flag::Parse),
                "-v" | "--version" => flags.insert(Flag::Version),
                "-h" | "--help" => {
                    print!("{USAGE}");
                    return;
                }
                "-W" | "--warnings" => flags.insert(Flag::Warnings),
                // `hemlis --review [--config F] [--rule R]... [--module-rules-only] [--json]
                //                 [--beam-edges F] [--update-baseline] [--no-baseline] [--fix]
                //                 [--list-rules] [files...]`
                "--review" => flags.insert(Flag::Review),
                "--config" => {
                    pending = Some(Pending::Config);
                    true
                }
                "--rule" => {
                    pending = Some(Pending::Rule);
                    true
                }
                "--beam-edges" => {
                    pending = Some(Pending::BeamEdges);
                    true
                }
                "--module-rules-only" => {
                    review.module_rules_only = true;
                    true
                }
                "--json" => {
                    review.json = true;
                    true
                }
                "--update-baseline" => {
                    review.update_baseline = true;
                    true
                }
                "--no-baseline" => {
                    review.no_baseline = true;
                    true
                }
                "--fix" => {
                    review.fix = true;
                    true
                }
                "--list-rules" => {
                    review.list_rules = true;
                    true
                }
                _ => {
                    eprintln!("Not a valid argument {} - aborting", arg);
                    continue;
                }
            };
        } else {
            parsing_options = false;
            files.push(arg);
        }
    }
    if let Some(p) = pending {
        eprintln!("Missing value for {:?} - aborting", p);
        std::process::exit(review::EXIT_ERROR);
    }

    if flags.contains(&Flag::Version) {
        println!("version: {}", version());
        return;
    }
    if flags.contains(&Flag::Review) {
        std::process::exit(review::run_cli(review, files));
    }
    if flags.contains(&Flag::Warnings) {
        list_warnings(files);
        return;
    }
    if flags.contains(&Flag::Resolve) {
        parse_and_resolve_names(lib_flags, files);
    } else {
        parse_modules(lib_flags, files);
    }
}
