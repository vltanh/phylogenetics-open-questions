#!/usr/bin/env python3
"""Build a deterministic, self-contained submission archive and hash manifest."""
import hashlib
import json
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDE = {"submission.zip", "submission.sha256", "manifest.json"}
SUFFIXES = {".aux", ".log", ".out", ".fls", ".fdb_latexmk", ".pyc"}


def main():
    files = sorted(p for p in ROOT.rglob("*") if p.is_file()
                   and p.relative_to(ROOT).as_posix() not in EXCLUDE
                   and p.suffix not in SUFFIXES
                   and not any(part in {"__pycache__", ".lake", ".git"} for part in p.parts))
    manifest = {"question_id": "rhodes2020.6", "status": "Partial",
                "new_finite_theorems": "Claimed", "lean_compiled": False,
                "kernel_checked": False, "comparator_run": False, "submitted": False,
                "project_path": ROOT.name + "/lean",
                "files": {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
                          for p in files}}
    path = ROOT / "manifest.json"
    path.write_text(json.dumps(manifest, indent=2) + "\n")
    files.append(path)
    archive = ROOT / "submission.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in sorted(files):
            info = zipfile.ZipInfo(ROOT.name + "/" + p.relative_to(ROOT).as_posix(),
                                   (2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, p.read_bytes())
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    (ROOT / "submission.sha256").write_text(digest + "  submission.zip\n")
    with zipfile.ZipFile(archive) as z:
        for name, expected in manifest["files"].items():
            assert hashlib.sha256(z.read(ROOT.name + "/" + name)).hexdigest() == expected
    print(json.dumps({"source_files": len(manifest["files"]), "archive_bytes": archive.stat().st_size,
                      "sha256": digest}, indent=2))


if __name__ == "__main__":
    main()
