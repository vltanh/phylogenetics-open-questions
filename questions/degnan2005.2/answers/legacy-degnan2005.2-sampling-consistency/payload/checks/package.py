#!/usr/bin/env python3
"""Build and verify a deterministic standalone submission archive."""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
OMIT_NAMES = {"submission.zip", "MANIFEST.sha256", "ARCHIVE.sha256", "build-output.txt"}
OMIT_SUFFIX = {".aux", ".log", ".out", ".fls", ".fdb_latexmk"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run():
    files = sorted(p for p in ROOT.rglob("*") if p.is_file()
                   and not any(part in {".lake", "__pycache__"} for part in p.parts)
                   and p.name not in OMIT_NAMES and p.suffix not in OMIT_SUFFIX)
    manifest = "".join(digest(p.read_bytes()) + "  " + p.relative_to(ROOT).as_posix() + "\n"
                       for p in files)
    (ROOT / "MANIFEST.sha256").write_text(manifest)
    files.append(ROOT / "MANIFEST.sha256")
    archive = ROOT / "submission.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in sorted(files):
            info = zipfile.ZipInfo(p.relative_to(ROOT).as_posix(), (2026,11,29,0,0,0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, p.read_bytes())
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        assert sorted(z.namelist()) == sorted(p.relative_to(ROOT).as_posix() for p in files)
        for p in files:
            assert z.read(p.relative_to(ROOT).as_posix()) == p.read_bytes()
    sha = digest(archive.read_bytes())
    (ROOT / "ARCHIVE.sha256").write_text(sha + "  submission.zip\n")
    return {"archive": "submission.zip", "files": len(files), "sha256": sha,
            "archive_check": "passed", "project_path": "lean", "lean_compiled": False}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
