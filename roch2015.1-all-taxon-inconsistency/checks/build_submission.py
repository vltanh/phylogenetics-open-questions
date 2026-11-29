#!/usr/bin/env python3
"""Create a deterministic self-contained submission archive and verify its bytes."""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parent.parent
ARCHIVE = ROOT/"submission.zip"
MANIFEST = ROOT/"submission-manifest.json"
IGNORE_DIRS = {".lake", "__pycache__", "tmp"}
IGNORE_SUFFIXES = {".pyc", ".aux", ".log", ".out", ".toc", ".fls", ".fdb_latexmk",
                   ".olean", ".ilean", ".zip", ".dvi", ".gz"}


def main():
    files = sorted(p for p in ROOT.rglob("*") if p.is_file()
                   and p != MANIFEST and p != ARCHIVE
                   and not any(part in IGNORE_DIRS for part in p.relative_to(ROOT).parts)
                   and p.suffix not in IGNORE_SUFFIXES)
    payload = {str(p.relative_to(ROOT)): p.read_bytes() for p in files}
    manifest = dict(package="roch2015.1-all-taxon-inconsistency", project_path="lean",
                    formal_status="source-reviewed-uncompiled", external_submission=False,
                    files={name: dict(size=len(data), sha256=hashlib.sha256(data).hexdigest())
                           for name, data in payload.items()})
    manifest_bytes = (json.dumps(manifest, indent=2, sort_keys=True)+"\n").encode()
    MANIFEST.write_bytes(manifest_bytes)
    payload[MANIFEST.name] = manifest_bytes
    with zipfile.ZipFile(ARCHIVE, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
        for name, data in sorted(payload.items()):
            info = zipfile.ZipInfo(name, date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            zf.writestr(info, data)
    with zipfile.ZipFile(ARCHIVE) as zf:
        assert set(zf.namelist()) == set(payload)
        for name, data in payload.items():
            assert zf.read(name) == data, name
    print(json.dumps(dict(archive=ARCHIVE.name, payload_files=len(files),
                          sha256=hashlib.sha256(ARCHIVE.read_bytes()).hexdigest(),
                          bytes=ARCHIVE.stat().st_size, verified=True), indent=2))


if __name__ == "__main__":
    main()
