#!/usr/bin/env python3
"""Deterministic review archive with exact member, byte and checksum validation."""
from pathlib import Path
import argparse
import hashlib
import io
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
SKIP = {"submission.zip", "submission-manifest.json", "submission.zip.sha256"}


def inputs():
    result = []
    for path in ROOT.rglob("*"):
        if not path.is_file():
            continue
        rel = path.relative_to(ROOT)
        if path.name in SKIP or ".lake" in rel.parts or "__pycache__" in rel.parts:
            continue
        if path.suffix in {".pyc", ".aux", ".log", ".out"}:
            continue
        result.append((rel.as_posix(), path.read_bytes()))
    return sorted(result)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    files = inputs()
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for name, data in files:
            info = zipfile.ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    data = buffer.getvalue()
    digest = hashlib.sha256(data).hexdigest()
    manifest = dict(format_version=1, question="gascuel2014.2", result_status="Claimed (scoped); catalogue Partial",
                    formal_status="Source-reviewed uncompiled draft; central theorem coverage complete", zip_sha256=digest,
                    files=[dict(path=n, bytes=len(d), sha256=hashlib.sha256(d).hexdigest()) for n, d in files])
    manifest_bytes = (json.dumps(manifest, indent=2) + "\n").encode()
    checksum = (digest + "  submission.zip\n").encode()
    for filename, expected in [("submission.zip", data), ("submission-manifest.json", manifest_bytes),
                               ("submission.zip.sha256", checksum)]:
        path = ROOT / filename
        if args.check:
            assert path.read_bytes() == expected, "stale artifact: " + filename
        else:
            path.write_bytes(expected)
    with zipfile.ZipFile(ROOT / "submission.zip") as z:
        assert z.namelist() == [n for n, _ in files]
        for name, expected in files:
            assert z.read(name) == expected, name
    print(json.dumps(dict(status="passed", files=len(files), zip_bytes=len(data), sha256=digest), indent=2))


if __name__ == "__main__":
    main()
