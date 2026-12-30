//! Unified-diff output for the line differ.
//!
//! This module is output formatting. It is deliberately ordinary code (loops allowed); the
//! recursion-only discipline applies to the algorithm in [`crate::lines`]. The contract is
//! `git apply(old, unified(old, new)) == new` and `git apply --reverse(new, patch) == old`, not
//! byte equality with Git's own hunk placement.

use crate::lines::{diff_text_with, split_lines, Algo};

// A cursor tracks consumed lines on each side. Unlike the old Op vector,
// it does not allocate a record per unchanged line.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Cursor {
    a: usize,
    b: usize,
}

impl Cursor {
    fn done(self, d: &crate::lines::LineDiff) -> bool {
        self.a == d.deleted.len() && self.b == d.inserted.len()
    }

    // Same ordering as the original renderer: deletions before insertions.
    fn step(&mut self, d: &crate::lines::LineDiff) -> u8 {
        if self.a < d.deleted.len() && d.deleted[self.a] {
            self.a += 1;
            b'-'
        } else if self.b < d.inserted.len() && d.inserted[self.b] {
            self.b += 1;
            b'+'
        } else {
            self.a += 1;
            self.b += 1;
            b' '
        }
    }

    fn context_before(self, n: usize) -> Self {
        Self { a: self.a - n, b: self.b - n }
    }

    fn context_after(self, n: usize) -> Self {
        Self { a: self.a + n, b: self.b + n }
    }
}

/// Whether the file is modified, created or deleted.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    /// The file exists on both sides.
    Modify,
    /// The file is absent on the old side.
    Create,
    /// The file is absent on the new side.
    Delete,
}

/// `prefix` + `name`, quoted the way Git quotes paths with control characters, quotes, backslashes or
/// non-ASCII bytes: in double quotes, with C escapes and octal for the rest.
fn quote_path(prefix: &str, name: &str) -> String {
    let full = format!("{prefix}{name}");
    if !full
        .bytes()
        .any(|b| b < 0x20 || b == 0x7f || b >= 0x80 || b == b'"' || b == b'\\')
    {
        return full;
    }
    let mut q = String::from("\"");
    for b in full.bytes() {
        match b {
            b'"' => q.push_str("\\\""),
            b'\\' => q.push_str("\\\\"),
            b'\t' => q.push_str("\\t"),
            b'\n' => q.push_str("\\n"),
            b'\r' => q.push_str("\\r"),
            0x20..=0x7e => q.push(b as char),
            _ => q.push_str(&format!("\\{b:03o}")),
        }
    }
    q.push('"');
    q
}

/// A `git apply`-able unified diff of `old` into `new` for a file called `name`, with `ctx` lines of
/// context. Returns an empty vector when the texts are equal.
#[must_use]
pub fn unified(old: &[u8], new: &[u8], name: &str, ctx: usize, algo: Algo) -> Vec<u8> {
    unified_with(old, new, name, ctx, algo, Kind::Modify, "100644")
}

/// Like [`unified`], for a file that may be created or deleted. `mode` is the file mode written on a
/// creation or deletion header, for example `100644`.
#[must_use]
pub fn unified_with(
    old: &[u8],
    new: &[u8],
    name: &str,
    ctx: usize,
    algo: Algo,
    kind: Kind,
    mode: &str,
) -> Vec<u8> {
    // Identical modifications have no output: skip both the edit search and
    // the full line split. Empty create/delete still need a mode header.
    if kind == Kind::Modify && old == new {
        return Vec::new();
    }
    let d = diff_text_with(old, new, algo);
    let (la, lb) = (split_lines(old), split_lines(new));
    let changed = d.deleted.iter().any(|x| *x) || d.inserted.iter().any(|x| *x);
    let mut w: Vec<u8> = Vec::new();
    if !changed && kind == Kind::Modify {
        return w;
    }
    let (qa, qb) = (quote_path("a/", name), quote_path("b/", name));
    w.extend_from_slice(format!("diff --git {qa} {qb}\n").as_bytes());
    match kind {
        Kind::Modify => w.extend_from_slice(format!("--- {qa}\n+++ {qb}\n").as_bytes()),
        Kind::Create => {
            w.extend_from_slice(format!("new file mode {mode}\n").as_bytes());
            if changed {
                w.extend_from_slice(format!("--- /dev/null\n+++ {qb}\n").as_bytes());
            }
        }
        Kind::Delete => {
            w.extend_from_slice(format!("deleted file mode {mode}\n").as_bytes());
            if changed {
                w.extend_from_slice(format!("--- {qa}\n+++ /dev/null\n").as_bytes());
            }
        }
    }
    let mut cursor = Cursor::default();
    let merge_gap = ctx.saturating_mul(2);
    while !cursor.done(&d) {
        // Find the next edit, retaining up to ctx unchanged lines before it.
        let mut leading = 0usize;
        let start = loop {
            if cursor.done(&d) {
                return w;
            }
            let before = cursor;
            if cursor.step(&d) != b' ' {
                break before.context_before(leading.min(ctx));
            }
            leading += 1;
        };
        // Find the final edit in this hunk. A gap of at most 2*ctx equal
        // lines merges two edits. Scan at most that gap past the last edit;
        // the following outer iteration resumes at the actual hunk end.
        let mut last_edit = cursor;
        let mut gap = 0usize;
        while !cursor.done(&d) {
            if cursor.step(&d) == b' ' {
                gap += 1;
                if gap > merge_gap {
                    break;
                }
            } else {
                last_edit = cursor;
                gap = 0;
            }
        }
        let end = last_edit.context_after(gap.min(ctx));
        let ac = end.a - start.a;
        let bc = end.b - start.b;
        let fa = if ac == 0 { start.a } else { start.a + 1 };
        let fb = if bc == 0 { start.b } else { start.b + 1 };
        w.extend_from_slice(format!("@@ -{fa},{ac} +{fb},{bc} @@\n").as_bytes());
        let mut emit = start;
        while emit != end {
            let before = emit;
            let tag = emit.step(&d);
            let line = if tag == b'+' { lb[before.b] } else { la[before.a] };
            w.push(tag);
            w.extend_from_slice(line);
            if line.last() != Some(&b'\n') {
                w.extend_from_slice(b"\n\\ No newline at end of file\n");
            }
        }
        cursor = end;
    }
    w
}

#[cfg(test)]
mod render_tests {
    use super::*;

    #[test]
    fn zero_context_offsets_for_disjoint_insertions_and_deletions() {
        let old = b"a\nb\nc\nd\ne\n";
        let new = b"X\na\nb\nd\ne\nY\n";
        let patch = unified(old, new, "file", 0, Algo::Minimal);
        assert_eq!(patch, b"diff --git a/file b/file\n--- a/file\n+++ b/file\n@@ -0,0 +1,1 @@\n+X\n@@ -3,1 +3,0 @@\n-c\n@@ -5,0 +6,1 @@\n+Y\n");
    }

    #[test]
    fn context_merges_at_exact_boundary_and_splits_past_it() {
        let a = b"a\nb\nc\nd\ne\nf\ng\nh\ni\n";
        let b = b"A\nb\nc\nD\ne\nf\ng\nH\ni\n";
        let s = String::from_utf8(unified(a, b, "file", 1, Algo::Minimal)).unwrap();
        assert_eq!(s.matches("@@ -").count(), 2);
        assert!(s.contains("@@ -1,5 +1,5 @@"));
        assert!(s.contains("@@ -7,3 +7,3 @@"));
        let all = String::from_utf8(unified(a, b, "file", usize::MAX, Algo::Minimal)).unwrap();
        assert_eq!(all.matches("@@ -").count(), 1);
    }

    #[test]
    fn unchanged_and_empty_mode_headers() {
        assert!(unified(b"foo", b"foo", "file", 3, Algo::Minimal).is_empty());
        assert_eq!(unified_with(b"", b"", "file", 3, Algo::Minimal, Kind::Create, "100644"),
            b"diff --git a/file b/file\nnew file mode 100644\n");
        assert_eq!(unified_with(b"", b"", "file", 3, Algo::Minimal, Kind::Delete, "100644"),
            b"diff --git a/file b/file\ndeleted file mode 100644\n");
    }
}
