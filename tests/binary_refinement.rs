//! Independent witnesses for the Wirefold extent and replay theorems.
//! Each malformed packet has its own correct manifest digest. Keep the
//! target pin fixed so that a pin failure cannot mask an extent regression.
#![cfg(unix)]
use std::{env, fs, process::Command};

#[test]
#[ignore = "requires WIREFOLD_INVENTORY pointing to the native WFD2 reader"]
fn replay_and_rejection_witnesses() {
    let wf = fs::canonicalize(env::var_os("WIREFOLD_INVENTORY").expect("set WIREFOLD_INVENTORY"))
        .unwrap();
    let dir = env::temp_dir().join(format!("dfdiff-replay-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("base"), b"abcd").unwrap();
    // COPY base[3], literal '!', COPY at the current output offset (2).
    // The last copy ends exactly at both limits. Reversing the comparison,
    // accepting empty spans, or indexing after advancing changes a witness.
    let cases: &[(&[u8], &str, &str)] = &[
        (
            b"WFD2\x01\x04\x03\x04\x02!\x05\0",
            "3a269ed37ef21da87e03b0747616f413317e8f225c2c8d743d1145c1dde5ef02",
            "",
        ),
        (
            b"WFD2\x01\x03\x03\x04\x02!\x05\0",
            "c7017c4fd57e99163d7daae4abae0993439548ba6a4affef7aab15b12e601593",
            "output extent",
        ),
        (
            b"WFD2\x01\x04\x03\x05\x02!\x05\0",
            "13766f03ae448c3ceb4301a8d4793b58901536a8cb666032dc79086dc96c3320",
            "copy extent",
        ),
        (
            b"WFD2\x01\x04\x03\x04\0\x05\0",
            "9ba473563afedd6e04e9e4b7e0deed76e9ae3ba3b8ac70d1158d994ee86c5c19",
            "output extent",
        ),
        (
            b"WFD2\x01\x05\x03\x04\x02!\x05\0",
            "15176ae227ba546496283cabfcf8cd8509b6380551880aa6c057aa963a9e3747",
            "incomplete or excessive program",
        ),
        (
            b"WFD2\x01\x84\0\x03\x04\x02!\x05\0",
            "87830955b8c7b7368dc14e9739d01cb618964ec07d6a4db0e98c47924db83742",
            "noncanonical integer",
        ),
        (
            b"WFD2\0d!cc",
            "119b691a59347b210e0859e9709160e087389c751b66f778581661303a49fd1c",
            "target identity",
        ),
    ];
    for &(manifest, pin, reason) in cases {
        fs::write(dir.join("manifest"), manifest).unwrap();
        let result = Command::new(env!("CARGO_BIN_EXE_dfdiff"))
            .current_dir(&dir)
            .args(["--binary-apply", "--wirefold-bin"])
            .arg(&wf)
            .args([
                "base",
                ".",
                pin,
                "88d4266fd4e6338d13b845fcf289579d209c897823b9217da3e161936f031589",
                "f792edd40a44709cd3ca6c79c87e8d747285ba5a7ffbbe03e2c82ad29cc840c6",
                "out",
            ])
            .output()
            .unwrap();
        let out = dir.join("out");
        if reason.is_empty() {
            assert!(result.status.success(), "{result:?}");
            assert_eq!(fs::read(&out).unwrap(), b"d!cd");
            fs::remove_file(out).unwrap();
        } else {
            assert_eq!(result.status.code(), Some(1), "{result:?}");
            assert!(
                String::from_utf8_lossy(&result.stderr).contains(reason),
                "{result:?}"
            );
            assert!(!out.try_exists().unwrap());
        }
        assert_eq!(fs::read_dir(&dir).unwrap().count(), 2);
    }
    fs::remove_file(dir.join("manifest")).unwrap();
    fs::remove_file(dir.join("base")).unwrap();
    fs::remove_dir(dir).unwrap();
}
