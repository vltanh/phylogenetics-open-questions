#!/usr/bin/env python3
"""Build/check a deterministic review archive with source and per-file hashes."""

from __future__ import annotations

import argparse
import hashlib
import io
import json
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parent.parent
OUTPUTS = {"submission.zip", "submission.sha256", "manifest.json"}
EXCLUDED_DIRS = {".lake", "__pycache__", ".git"}
EXCLUDED_SUFFIXES = {".pyc", ".aux", ".log", ".out", ".fdb_latexmk", ".fls", ".synctex.gz"}
FIXED_TIME = (2026, 11, 29, 0, 0, 0)


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def source_files() -> list[Path]:
    return sorted(p for p in ROOT.rglob("*") if p.is_file()
                  and not set(p.relative_to(ROOT).parts) & EXCLUDED_DIRS
                  and p.suffix not in EXCLUDED_SUFFIXES
                  and p.relative_to(ROOT).as_posix() not in OUTPUTS)


def build() -> tuple[bytes, bytes, bytes]:
    files = source_files()
    entries = [{"path": p.relative_to(ROOT).as_posix(),
                "bytes": p.stat().st_size, "sha256": sha(p.read_bytes())} for p in files]
    manifest = {
        "format": "hd-permutation-review-package-v1",
        "question": "szabo2016.1", "research_status": "Partial",
        "proof_status": "source-reviewed-uncompiled",
        "lean_toolchain": "leanprover/lean4:v4.37.0-rc1",
        "mathlib_revision": "31ce06eaadf4a200c0e1407c5f10953cf606b8f8",
        "manifest_scope": "All source/deliverable files except the manifest, archive and archive hash.",
        "files": entries,
    }
    manifest_bytes = (json.dumps(manifest, indent=2, ensure_ascii=False) + "\n").encode()
    members = [(e["path"], (ROOT / e["path"]).read_bytes()) for e in entries]
    members.append(("manifest.json", manifest_bytes))
    out = io.BytesIO()
    with ZipFile(out, "w", compression=ZIP_DEFLATED, compresslevel=9) as archive:
        for relative, data in sorted(members):
            item = ZipInfo(f"{ROOT.name}/{relative}", FIXED_TIME)
            item.compress_type = ZIP_DEFLATED
            item.create_system = 3
            item.external_attr = 0o100644 << 16
            archive.writestr(item, data, compress_type=ZIP_DEFLATED, compresslevel=9)
    zip_bytes = out.getvalue()
    hash_bytes = f"{sha(zip_bytes)}  submission.zip\n".encode()
    return manifest_bytes, zip_bytes, hash_bytes


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify without changing files")
    args = parser.parse_args()
    manifest, archive, digest = build()
    for name, data in (("manifest.json", manifest), ("submission.zip", archive),
                       ("submission.sha256", digest)):
        path = ROOT / name
        if args.check:
            assert path.read_bytes() == data, f"Stale or inconsistent {name}; rebuild package"
        else:
            path.write_bytes(data)
    with ZipFile(io.BytesIO(archive)) as zf:
        assert zf.testzip() is None
        count = len(zf.infolist())
    print(json.dumps({"status": "matched" if args.check else "built",
                      "archive_files": count, "archive_bytes": len(archive),
                      "sha256": sha(archive), "lean_compiled": False}, indent=2))


if __name__ == "__main__":
    main()
