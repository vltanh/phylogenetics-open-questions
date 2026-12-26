#!/usr/bin/env python3
"""Create/check a reproducible submission archive and SHA-256 manifest.

Run again after editing or rendering the paper. No compiler or external service
is called. All payloads are included except build debris and submission outputs.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import io
import json
import tarfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEST = ROOT / "submission"
EXCLUDE_PARTS = {"submission", ".lake", ".git", "__pycache__"}
EXCLUDE_SUFFIXES = {".aux", ".log", ".out", ".toc", ".pyc"}


def build() -> tuple[bytes, str, dict]:
    paths = [p for p in sorted(ROOT.rglob("*")) if p.is_file() and not p.is_symlink()
             and not (set(p.relative_to(ROOT).parts) & EXCLUDE_PARTS)
             and p.suffix not in EXCLUDE_SUFFIXES]
    payloads = [(str(p.relative_to(ROOT)), p.read_bytes()) for p in paths]
    manifest = "".join(f"{hashlib.sha256(data).hexdigest()}  {name}\n" for name, data in payloads)
    tarbuf = io.BytesIO()
    with tarfile.open(fileobj=tarbuf, mode="w", format=tarfile.PAX_FORMAT) as archive:
        for name, data in [("MANIFEST.sha256", manifest.encode())] + payloads:
            info = tarfile.TarInfo(f"{ROOT.name}/{name}")
            info.size = len(data)
            info.mtime = 0
            info.mode = 0o644
            info.uid = info.gid = 0
            info.uname = info.gname = ""
            archive.addfile(info, io.BytesIO(data))
    gzbuf = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=gzbuf, mtime=0, compresslevel=9) as gz:
        gz.write(tarbuf.getvalue())
    data = gzbuf.getvalue()
    report = {
        "archive": f"{ROOT.name}.tar.gz",
        "sha256": hashlib.sha256(data).hexdigest(),
        "bytes": len(data),
        "payload_files": len(payloads),
        "manifest": "manifest.sha256",
        "reproducible": True,
        "lean_status": "see the catalogue assessment for this source revision",
        "submission_status": "prepared; not submitted",
    }
    return data, manifest, report


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    archive, manifest, report = build()
    files = {
        DEST / f"{ROOT.name}.tar.gz": archive,
        DEST / "manifest.sha256": manifest.encode(),
        DEST / "package.json": (json.dumps(report, indent=2) + "\n").encode(),
    }
    for path, data in files.items():
        if args.check:
            assert path.exists() and path.read_bytes() == data, f"Regenerate {path.name}"
        else:
            DEST.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
