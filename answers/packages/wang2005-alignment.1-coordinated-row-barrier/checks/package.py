#!/usr/bin/env python3
"""Build a deterministic Palomar handoff archive from the reviewed snapshot."""
from __future__ import annotations

import hashlib
import io
import json
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
OMIT = {"submission.zip", "submission.zip.sha256", "MANIFEST.sha256"}
OMIT_DIRS = {"__pycache__", ".lake", ".git", ".pytest_cache"}
OMIT_SUFFIX = {".aux", ".log", ".out", ".toc", ".pyc", ".fdb_latexmk", ".fls"}


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def inputs() -> list[Path]:
    return sorted(p for p in ROOT.rglob("*") if p.is_file()
                  and p.name not in OMIT and not any(x in OMIT_DIRS for x in p.relative_to(ROOT).parts)
                  and p.suffix not in OMIT_SUFFIX)


def build() -> dict:
    files = inputs()
    manifest = "".join(sha(p.read_bytes()) + "  " + str(p.relative_to(ROOT)) + "\n" for p in files)
    (ROOT / "MANIFEST.sha256").write_text(manifest)
    files += [ROOT / "MANIFEST.sha256"]
    output = io.BytesIO()
    with zipfile.ZipFile(output, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for path in sorted(files):
            info = zipfile.ZipInfo(str(path.relative_to(ROOT)), date_time=(2000, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, path.read_bytes(), compresslevel=9)
    data = output.getvalue()
    (ROOT / "submission.zip").write_bytes(data)
    digest = sha(data)
    (ROOT / "submission.zip.sha256").write_text(digest + "  submission.zip\n")
    return {"archive": "submission.zip", "files": len(files), "bytes": len(data), "sha256": digest}


if __name__ == "__main__":
    print(json.dumps(build(), sort_keys=True))
