#!/usr/bin/env python3
"""Build and byte-check the reproducible, source-complete submission archive."""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "submission.zip"
EXCLUDED = {"__pycache__", ".lake", ".git"}
SUFFIXES = {".aux", ".log", ".out", ".toc", ".pyc", ".synctex.gz"}


def included(path):
    rel = path.relative_to(ROOT)
    return (path.is_file() and path != OUTPUT
            and not any(p in EXCLUDED for p in rel.parts)
            and path.suffix not in SUFFIXES
            and not path.name.endswith(".synctex.gz"))


paths = sorted(p for p in ROOT.rglob("*") if included(p))
with zipfile.ZipFile(OUTPUT, "w", compression=zipfile.ZIP_DEFLATED) as archive:
    for path in paths:
        name = str(Path(ROOT.name) / path.relative_to(ROOT))
        entry = zipfile.ZipInfo(name, date_time=(2026, 11, 29, 0, 0, 0))
        entry.compress_type = zipfile.ZIP_DEFLATED
        entry.external_attr = 0o100644 << 16
        archive.writestr(entry, path.read_bytes())
with zipfile.ZipFile(OUTPUT) as archive:
    assert archive.testzip() is None
    assert len(archive.namelist()) == len(paths)
    for path in paths:
        name = str(Path(ROOT.name) / path.relative_to(ROOT))
        assert archive.read(name) == path.read_bytes(), name
print(json.dumps({"archive": OUTPUT.name, "files": len(paths),
                  "sha256": hashlib.sha256(OUTPUT.read_bytes()).hexdigest(),
                  "byte_check": "passed"}, indent=2))
