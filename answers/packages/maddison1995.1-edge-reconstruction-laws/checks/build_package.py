#!/usr/bin/env python3
"""Build a deterministic, self-contained submission archive; never runs Lean."""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "palomar-submission.zip"
MANIFEST = ROOT / "MANIFEST.sha256"
SKIP_SUFFIX = {".aux", ".log", ".out", ".pyc"}


def included(path):
    rel = path.relative_to(ROOT)
    return (path.is_file() and path not in {ARCHIVE, MANIFEST}
            and path.suffix not in SKIP_SUFFIX
            and not any(x in {"__pycache__", ".lake", "tmp", ".git"} for x in rel.parts))


def main():
    files = sorted(p for p in ROOT.rglob("*") if included(p))
    MANIFEST.write_text("".join(
        hashlib.sha256(p.read_bytes()).hexdigest() + "  " + p.relative_to(ROOT).as_posix() + "\n"
        for p in files))
    with zipfile.ZipFile(ARCHIVE, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for path in sorted(files + [MANIFEST]):
            info = zipfile.ZipInfo(path.relative_to(ROOT).as_posix(), (2026, 11, 29, 0, 0, 0))
            info.external_attr = 0o644 << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            z.writestr(info, path.read_bytes())
    with zipfile.ZipFile(ARCHIVE) as z:
        for path in files + [MANIFEST]:
            assert z.read(path.relative_to(ROOT).as_posix()) == path.read_bytes()
    print(json.dumps({"files": len(files) + 1, "archive": ARCHIVE.name,
                      "sha256": hashlib.sha256(ARCHIVE.read_bytes()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
