#!/usr/bin/env python3
"""Build a deterministic submission archive without compiling Lean."""
import hashlib
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
OMIT_NAMES = {"submission.zip", "submission.sha256", "MANIFEST.sha256"}
OMIT_PARTS = {"__pycache__", ".lake", "render", ".git"}
OMIT_SUFFIXES = {".pyc", ".aux", ".log", ".out", ".toc", ".synctex.gz"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    paths = [p for p in ROOT.rglob("*") if p.is_file()
             and p.name not in OMIT_NAMES
             and not OMIT_PARTS.intersection(p.relative_to(ROOT).parts)
             and p.suffix not in OMIT_SUFFIXES]
    paths.sort(key=lambda p: p.relative_to(ROOT).as_posix())
    payload = {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in paths}
    manifest = "".join(f"{digest(data)}  {name}\n" for name, data in payload.items())
    (ROOT / "MANIFEST.sha256").write_text(manifest)
    payload["MANIFEST.sha256"] = manifest.encode()
    target = ROOT / "submission.zip"
    with zipfile.ZipFile(target, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for name, data in sorted(payload.items()):
            info = zipfile.ZipInfo(name, date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, data)
    archive_hash = digest(target.read_bytes())
    (ROOT / "submission.sha256").write_text(archive_hash + "  submission.zip\n")
    with zipfile.ZipFile(target) as z:
        assert z.testzip() is None
        for name, data in payload.items():
            assert z.read(name) == data
    print(f"{len(payload)} entries; {target.stat().st_size} bytes; SHA256 {archive_hash}")


if __name__ == "__main__":
    main()
