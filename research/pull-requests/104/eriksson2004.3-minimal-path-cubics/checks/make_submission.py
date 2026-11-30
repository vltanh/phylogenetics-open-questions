#!/usr/bin/env python3
"""Build a reproducible submission archive; this does not submit or run Lean."""

import hashlib
import json
from pathlib import Path
import zipfile


ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "submission"
EXCLUDED_DIRS = {"submission", ".git", ".lake", "__pycache__"}
EXCLUDED_SUFFIXES = {".aux", ".log", ".out", ".toc", ".pyc", ".olean", ".ilean"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    files = [p for p in sorted(ROOT.rglob("*")) if p.is_file()
             and not any(part in EXCLUDED_DIRS for part in p.relative_to(ROOT).parts)
             and p.suffix not in EXCLUDED_SUFFIXES]
    required = ["docs/paper.pdf", "docs/paper.tex", "lean/lean-toolchain",
                "lean/lakefile.toml", "lean/lake-manifest.json", "lean/LICENSE"]
    assert all((ROOT / p).is_file() for p in required), "Missing submission input"
    contents = [(p.relative_to(ROOT).as_posix(), p.read_bytes()) for p in files]
    manifest = {
        "question_directory": ROOT.name,
        "project_directory": f"{ROOT.name}/lean",
        "verification": "Source-reviewed proof drafts; Lean compilation, kernel, Comparator and NanoDa not run.",
        "submission": "Prepared only; no external submission made.",
        "files": [{"path": name, "bytes": len(data), "sha256": digest(data)}
                  for name, data in contents],
    }
    manifest_data = (json.dumps(manifest, indent=2) + "\n").encode()
    DEST.mkdir(exist_ok=True)
    archive = DEST / "palomar-submission.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED,
                         compresslevel=9) as z:
        for name, data in contents + [("SUBMISSION_MANIFEST.json", manifest_data)]:
            entry = zipfile.ZipInfo(f"{ROOT.name}/{name}", (2026, 11, 29, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            entry.compress_type = zipfile.ZIP_DEFLATED
            z.writestr(entry, data, compresslevel=9)
    (DEST / "manifest.json").write_bytes(manifest_data)
    (DEST / "SHA256SUMS").write_text(
        f"{digest(archive.read_bytes())}  submission/palomar-submission.zip\n")
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        for name, data in contents:
            assert z.read(f"{ROOT.name}/{name}") == data
    print(f"Prepared {archive.relative_to(ROOT)}: {len(contents)} files; hashes and ZIP integrity checked.")
    print("No external submission or Lean verification was performed.")


if __name__ == "__main__":
    main()
