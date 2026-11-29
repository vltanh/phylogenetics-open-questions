#!/usr/bin/env python3
"""Create or verify a deterministic, byte-for-byte source submission ZIP."""
from __future__ import annotations

import argparse
import hashlib
import io
import json
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED_NAMES = {"submission.zip", "submission.sha256", "PAYLOAD_SHA256.json"}
EXCLUDED_SUFFIXES = {".aux", ".log", ".out", ".fls", ".fdb_latexmk", ".pyc"}


def payload():
    result = {}
    for p in sorted(ROOT.rglob("*")):
        if not p.is_file() or p.name in EXCLUDED_NAMES or p.suffix in EXCLUDED_SUFFIXES:
            continue
        rel = p.relative_to(ROOT)
        if any(part in {".git", ".lake", "__pycache__"} for part in rel.parts):
            continue
        result[str(rel)] = p.read_bytes()
    return result


def bundle(files):
    hashes = {n: hashlib.sha256(b).hexdigest() for n, b in files.items()}
    manifest = (json.dumps(hashes, indent=2, sort_keys=True) + "\n").encode()
    all_files = dict(files)
    all_files["PAYLOAD_SHA256.json"] = manifest
    out = io.BytesIO()
    with zipfile.ZipFile(out, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for name, data in sorted(all_files.items()):
            info = zipfile.ZipInfo(name, (2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, data)
    archive = out.getvalue()
    digest = hashlib.sha256(archive).hexdigest()
    return manifest, archive, (digest + "  submission.zip\n").encode()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    files = payload()
    manifest, archive, digest = bundle(files)
    outputs = {"PAYLOAD_SHA256.json": manifest, "submission.zip": archive,
               "submission.sha256": digest}
    for name, data in outputs.items():
        if args.check:
            assert (ROOT / name).read_bytes() == data, f"stale artifact: {name}"
        else:
            (ROOT / name).write_bytes(data)
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        for name, data in files.items():
            assert z.read(name) == data, name
    print(f"PASS: {len(files)} source payload members, exact byte replay and archive digest.")


if __name__ == "__main__":
    main()
