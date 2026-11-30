#!/usr/bin/env python3
"""Produce a deterministic, self-contained source/manuscript submission archive."""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "submission"
OUT.mkdir(exist_ok=True)
ARCHIVE = OUT / "palomar-package.zip"
IGNORED_SUFFIXES = {".aux", ".log", ".out", ".fls", ".fdb_latexmk", ".pyc"}


def included(path):
    rel = path.relative_to(ROOT)
    return (path.is_file() and rel.parts[0] != "submission"
            and not any(part in {".lake", "__pycache__"} for part in rel.parts)
            and path.suffix not in IGNORED_SUFFIXES
            and not path.name.startswith("build-pass")
            and not path.name.endswith(".synctex.gz"))


files = sorted(path for path in ROOT.rglob("*") if included(path))
manifest = []
with zipfile.ZipFile(ARCHIVE, "w", compression=zipfile.ZIP_DEFLATED,
                     compresslevel=9) as archive:
    for path in files:
        relative = path.relative_to(ROOT).as_posix()
        content = path.read_bytes()
        info = zipfile.ZipInfo(f"{ROOT.name}/{relative}", date_time=(2026, 11, 30, 0, 0, 0))
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = 0o644 << 16
        archive.writestr(info, content)
        manifest.append({"path": relative, "bytes": len(content),
                         "sha256": hashlib.sha256(content).hexdigest()})
digest = hashlib.sha256(ARCHIVE.read_bytes()).hexdigest()
(OUT / "SHA256SUMS").write_text(f"{digest}  {ARCHIVE.name}\n")
(OUT / "CONTENTS.json").write_text(json.dumps({
    "archive": ARCHIVE.name, "sha256": digest, "file_count": len(files),
    "files": manifest, "lean_compiled": False, "comparator_run": False,
}, indent=2) + "\n")
with zipfile.ZipFile(ARCHIVE) as archive:
    assert archive.testzip() is None
    assert len(archive.namelist()) == len(files)
    for item in manifest:
        content = archive.read(f"{ROOT.name}/{item['path']}")
        assert hashlib.sha256(content).hexdigest() == item["sha256"]
print(json.dumps({"result": "PASS", "archive": str(ARCHIVE.relative_to(ROOT)),
                  "files": len(files), "bytes": ARCHIVE.stat().st_size,
                  "sha256": digest, "archive_crc_and_contents_checked": True}, indent=2))
