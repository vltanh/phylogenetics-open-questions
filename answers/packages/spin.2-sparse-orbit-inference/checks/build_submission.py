#!/usr/bin/env python3
"""Deterministic submission archive with a checked SHA-256 payload manifest."""
import argparse
import hashlib
import io
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDE = {"submission.zip", "submission.sha256", "MANIFEST.sha256"}
TEMP_EXT = {".aux", ".log", ".out", ".pyc", ".synctex.gz"}


def payload():
    files = []
    for p in sorted(ROOT.rglob("*")):
        if not p.is_file() or p.name in EXCLUDE or p.suffix in TEMP_EXT:
            continue
        if any(x in {".lake", "__pycache__", "rendered"} for x in p.relative_to(ROOT).parts):
            continue
        files.append((p.relative_to(ROOT).as_posix(), p.read_bytes()))
    return files


def build():
    files = payload()
    assert any(n == "docs/paper.pdf" for n, _ in files), "paper PDF is missing"
    manifest = "".join(hashlib.sha256(data).hexdigest() + "  " + name + "\n" for name, data in files).encode()
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for name, data in files + [("MANIFEST.sha256", manifest)]:
            info = zipfile.ZipInfo(name, date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, data)
    zipped = buf.getvalue()
    digest = (hashlib.sha256(zipped).hexdigest() + "  submission.zip\n").encode()
    return {"MANIFEST.sha256": manifest, "submission.zip": zipped, "submission.sha256": digest}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for name, data in build().items():
        if args.check:
            assert (ROOT / name).read_bytes() == data, "stale " + name
        else:
            (ROOT / name).write_bytes(data)
    print("PASS: deterministic archive and payload manifest")


if __name__ == "__main__":
    main()
