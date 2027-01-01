//! `dfdiff`: a git-diff-compatible unified diff on the difffold line differ.
//!
//! usage: dfdiff [-U N] [--histogram] OLD NEW
//!        GIT_EXTERNAL_DIFF=dfdiff git diff      (git passes seven arguments; both forms work)
//! Output starts with `diff --git a/PATH b/PATH`, so `git apply` accepts it. This binary is output
//! plumbing: the algorithm is `difffold::lines`.
use difffold::lines::Algo;
use std::io::Write;

// The binary data path has a single owner: the explicitly configured native
// Wirefold executable, using its pinned upstream FastCDC implementation.
type BinaryCommand<'a> = (&'a str, &'static str, &'a [String]);

fn binary_command(args: &[String]) -> Option<Result<BinaryCommand<'_>, &'static str>> {
    let mode = args.first()?.as_str();
    let (operation, count) = match mode {
        "--binary-plan" => ("chunk-plan", 1),
        "--binary-pack" => ("delta-pack", 3),
        "--binary-apply" => ("delta-apply", 6),
        _ => return None,
    };
    if args.len() != count + 3 || args[1] != "--wirefold-bin" || args[2].is_empty() {
        return Some(Err(
            "binary mode requires --wirefold-bin PATH and exact positional arguments",
        ));
    }
    Some(Ok((&args[2], operation, &args[3..])))
}

fn main() {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    // An explicit pack-only selector lets operators roll out readers first.
    // Leave all three existing argument vectors valid, including literal
    // filenames that happen to look like options.
    let mut format = None;
    if args.first().is_some_and(|arg| arg == "--binary-pack")
        && args
            .get(1)
            .is_some_and(|arg| arg.starts_with("--wirefold-format="))
    {
        let flag = args.remove(1);
        match flag.as_str() {
            "--wirefold-format=v1" => format = Some("v1"),
            "--wirefold-format=v2" => format = Some("v2"),
            "--wirefold-format=v3" => format = Some("v3"),
            _ => {
                eprintln!("expected --wirefold-format=v1, v2 or v3");
                std::process::exit(1);
            }
        }
    }
    if let Some(command) = binary_command(&args) {
        match command {
            Ok((executable, operation, rest)) => {
                let mut child = std::process::Command::new(executable);
                child.arg(operation).args(rest);
                if let Some(version) = format {
                    child.env("WIREFOLD_DELTA_FORMAT", version);
                }
                // Keep cancellation and the publication lifetime attached to
                // the caller's PID. A killed wrapper must not orphan a writer.
                #[cfg(unix)]
                {
                    use std::os::unix::process::CommandExt;
                    let error = child.exec();
                    eprintln!("native Wirefold transfer failed: {error}");
                }
                #[cfg(not(unix))]
                match child.status() {
                    Ok(status) => std::process::exit(status.code().unwrap_or(1)),
                    Err(error) => eprintln!("native Wirefold transfer failed: {error}"),
                }
            }
            Err(error) => eprintln!("{error}"),
        }
        std::process::exit(1);
    }
    let mut ctx = 3usize;
    let mut algo = Algo::Minimal;
    let mut files = Vec::new();
    while !args.is_empty() {
        let a = args.remove(0);
        if a == "-U" {
            ctx = args.remove(0).parse().expect("context lines");
        } else if let Some(n) = a.strip_prefix("-U") {
            ctx = n.parse().expect("context lines");
        } else if a == "--histogram" {
            algo = Algo::Histogram;
        } else if a == "--minimal" {
            algo = Algo::Minimal;
        } else {
            files.push(a);
        }
    }
    // GIT_EXTERNAL_DIFF passes: path old-file old-hex old-mode new-file new-hex new-mode.
    let (name, old_path, new_path) = if files.len() == 7 {
        (files[0].clone(), files[1].clone(), files[4].clone())
    } else {
        (files[1].clone(), files[0].clone(), files[1].clone())
    };
    let (old_absent, new_absent) = (old_path == "/dev/null", new_path == "/dev/null");
    let old = if old_absent {
        Vec::new()
    } else {
        std::fs::read(&old_path).expect("read old")
    };
    let new = if new_absent {
        Vec::new()
    } else {
        std::fs::read(&new_path).expect("read new")
    };
    // GIT_EXTERNAL_DIFF passes the modes as the fourth and seventh arguments.
    let (kind, mode) = match (old_absent, new_absent) {
        (true, _) => (
            difffold::unified::Kind::Create,
            files.get(6).cloned().unwrap_or_else(|| "100644".into()),
        ),
        (_, true) => (
            difffold::unified::Kind::Delete,
            files.get(3).cloned().unwrap_or_else(|| "100644".into()),
        ),
        _ => (difffold::unified::Kind::Modify, "100644".into()),
    };
    let patch = difffold::unified::unified_with(&old, &new, &name, ctx, algo, kind, &mode);
    std::io::stdout().write_all(&patch).unwrap();
}

#[cfg(test)]
mod binary_tests {
    use super::binary_command;
    #[test]
    fn dispatch_is_explicit_and_does_not_change_text_modes() {
        let args = |values: &[&str]| values.iter().map(|s| (*s).to_owned()).collect::<Vec<_>>();
        let good = args(&[
            "--binary-pack",
            "--wirefold-bin",
            "/path/to/wirefold-inventory",
            "old",
            "new",
            "out",
        ]);
        let (exe, op, files) = binary_command(&good).unwrap().unwrap();
        assert_eq!(
            (exe, op, files.len()),
            ("/path/to/wirefold-inventory", "delta-pack", 3)
        );
        assert!(binary_command(&args(&["--binary-apply", "old", "out"]))
            .unwrap()
            .is_err());
        assert!(binary_command(&args(&["--histogram", "old", "new"])).is_none());
    }
}
