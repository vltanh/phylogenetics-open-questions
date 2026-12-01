#!/usr/bin/env python3
"""Build or byte-verify a deterministic, complete source submission archive."""
from pathlib import Path
import argparse
import hashlib
import io
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
GENERATED = {"submission.zip", "submission.zip.sha256", "submission-manifest.json"}
SKIP_PARTS = {".git", ".lake", "__pycache__"}
SKIP_SUFFIXES = {".aux", ".log", ".out", ".toc", ".fls", ".fdb_latexmk", ".pyc"}


def outputs():
    payload = []
    for p in sorted(ROOT.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(ROOT)
        if any(part in SKIP_PARTS for part in rel.parts):
            continue
        if rel.as_posix() in GENERATED or p.suffix in SKIP_SUFFIXES:
            continue
        payload.append((rel.as_posix(), p.read_bytes()))
    manifest = {
        "package": ROOT.name,
        "verification": "Partial result. All 21 finite-model targets passed pinned Lean, enforcing audit, and sandboxed default-kernel Comparator.",
        "files": [{"path": name, "bytes": len(data),
                   "sha256": hashlib.sha256(data).hexdigest()} for name, data in payload],
    }
    manifest_bytes = (json.dumps(manifest, indent=2) + "\n").encode()
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for name, data in payload + [("submission-manifest.json", manifest_bytes)]:
            info = zipfile.ZipInfo(f"{ROOT.name}/{name}", (2026, 11, 29, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            archive.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    archive_bytes = buffer.getvalue()
    checksum = (hashlib.sha256(archive_bytes).hexdigest() + "  submission.zip\n").encode()
    return {"submission.zip": archive_bytes,
            "submission.zip.sha256": checksum,
            "submission-manifest.json": manifest_bytes}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = outputs()
    for name, data in result.items():
        path = ROOT / name
        if args.check:
            if not path.exists() or path.read_bytes() != data:
                raise SystemExit(f"Archive or manifest is stale: {name}")
        else:
            path.write_bytes(data)
    with zipfile.ZipFile(io.BytesIO(result["submission.zip"])) as archive:
        if archive.testzip() is not None:
            raise SystemExit("Archive CRC verification failed")
    print(("Verified" if args.check else "Built") + " deterministic archive and SHA-256 manifest.")


if __name__ == "__main__":
    main()
