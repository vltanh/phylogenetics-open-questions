#!/usr/bin/env python3
"""Build a deterministic source/PDF archive, including all current review notes."""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
OMIT_NAMES = {"submission.zip", "submission.sha256", "PACKAGE_MANIFEST.json"}
OMIT_DIRS = {"__pycache__", ".lake", ".git"}
OMIT_SUFFIXES = {".aux", ".log", ".out", ".pyc", ".olean", ".ilean"}


def payload():
    return sorted(p for p in ROOT.rglob("*") if p.is_file()
                  and p.name not in OMIT_NAMES
                  and not OMIT_DIRS.intersection(p.relative_to(ROOT).parts)
                  and p.suffix not in OMIT_SUFFIXES)


def main():
    files = payload()
    manifest = {"format": "sha256", "files": {
        str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in files}}
    path = ROOT / "PACKAGE_MANIFEST.json"
    path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    files.append(path)
    archive = ROOT / "submission.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in sorted(files):
            info = zipfile.ZipInfo(str(p.relative_to(ROOT)), date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, p.read_bytes(), compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    (ROOT / "submission.sha256").write_text(f"{digest}  submission.zip\n")
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        for name, expected in manifest["files"].items():
            assert hashlib.sha256(z.read(name)).hexdigest() == expected
    print(f"Packaged {len(files)} files; SHA-256 {digest}")


if __name__ == "__main__":
    main()
