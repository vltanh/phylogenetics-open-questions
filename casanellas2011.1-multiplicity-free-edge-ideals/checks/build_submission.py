#!/usr/bin/env python3
"""Build and verify the complete review/submission bundle without compiling Lean."""
from __future__ import annotations

import hashlib
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
GENERATED = {"SHA256SUMS", "submission.zip", "submission.zip.sha256"}
EXCLUDED_PARTS = {"__pycache__", ".lake", ".git", ".pytest_cache"}
EXCLUDED_SUFFIXES = {".pyc", ".pyo", ".aux", ".log", ".out", ".toc", ".synctex.gz"}


def included(path):
    rel = path.relative_to(ROOT)
    return (path.is_file() and not path.is_symlink()
            and str(rel) not in GENERATED
            and not EXCLUDED_PARTS.intersection(rel.parts)
            and path.suffix not in EXCLUDED_SUFFIXES
            and not path.name.endswith(".synctex.gz"))


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    paths = sorted((p for p in ROOT.rglob("*") if included(p)),
                   key=lambda p: p.relative_to(ROOT).as_posix())
    payload = {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in paths}
    manifest = "".join(f"{digest(data)}  {name}\n" for name, data in payload.items())
    (ROOT / "SHA256SUMS").write_text(manifest)
    payload["SHA256SUMS"] = manifest.encode()
    archive = ROOT / "submission.zip"
    with ZipFile(archive, "w", compression=ZIP_DEFLATED, compresslevel=9) as out:
        for name in sorted(payload):
            info = ZipInfo(name, date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            out.writestr(info, payload[name])
    with ZipFile(archive) as check:
        assert check.testzip() is None
        assert sorted(check.namelist()) == sorted(payload)
        for name, data in payload.items():
            assert digest(check.read(name)) == digest(data), name
    (ROOT / "submission.zip.sha256").write_text(f"{digest(archive.read_bytes())}  submission.zip\n")
    print(f"Verified {len(payload)} archive entries; {archive.stat().st_size} bytes")


if __name__ == "__main__":
    main()
