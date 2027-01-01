//! Process-level contract. No installed Wirefold or shell command parsing required.
#![cfg(unix)]
use std::{
    fs,
    os::unix::{fs::PermissionsExt, process::ExitStatusExt},
    process::Command,
};

fn invoke(mode: &str, exe: &std::path::Path, args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_dfdiff"))
        .args([mode, "--wirefold-bin"])
        .arg(exe)
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn binary_process_contract() {
    let dir = std::env::temp_dir().join(format!("dfdiff process {}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let exe = dir.join("transfer tool");
    let fail = invoke("--binary-plan", &exe, &["x"]);
    assert!(!fail.status.success());
    assert!(String::from_utf8_lossy(&fail.stderr).contains("native Wirefold transfer failed"));
    fs::write(
        &exe,
        "#!/bin/sh\nprintf '%s\\n' \"$@\"\necho child-error >&2\nexit 37\n",
    )
    .unwrap();
    fs::set_permissions(&exe, fs::Permissions::from_mode(0o700)).unwrap();
    let files = ["a b", "$(exit 9)", "--", "bp", "tp", "out; echo bad"];
    for (mode, op, n) in [
        ("--binary-plan", "chunk-plan", 1),
        ("--binary-pack", "delta-pack", 3),
        ("--binary-apply", "delta-apply", 6),
    ] {
        let got = invoke(mode, &exe, &files[..n]);
        assert_eq!(got.status.code(), Some(37));
        assert_eq!(got.stderr, b"child-error\n");
        assert_eq!(
            got.stdout,
            format!("{op}\n{}\n", files[..n].join("\n")).as_bytes()
        );
        let short = invoke(mode, &exe, &files[..n - 1]);
        assert_eq!(short.status.code(), Some(1));
        assert!(short.stdout.is_empty());
    }
    fs::write(&exe, "#!/bin/sh\nkill -TERM $$\n").unwrap();
    assert_eq!(
        invoke("--binary-plan", &exe, &["x"]).status.signal(),
        Some(15)
    );
    fs::write(&exe, "#!/bin/sh\necho \"$WIREFOLD_DELTA_FORMAT $@\"\n").unwrap();
    for version in ["v1", "v2", "v3", "v4"] {
        let result = Command::new(env!("CARGO_BIN_EXE_dfdiff"))
            .args([
                "--binary-pack",
                &format!("--wirefold-format={version}"),
                "--wirefold-bin",
            ])
            .arg(&exe)
            .args(["old", "new", "dir"])
            .output()
            .unwrap();
        if version == "v4" {
            assert_eq!(result.status.code(), Some(1));
            assert!(result.stdout.is_empty());
        } else {
            assert!(result.status.success());
            assert_eq!(
                result.stdout,
                format!("{version} delta-pack old new dir\n").as_bytes()
            );
        }
    }
    fs::remove_file(exe).unwrap();
    fs::remove_dir(dir).unwrap();
}
