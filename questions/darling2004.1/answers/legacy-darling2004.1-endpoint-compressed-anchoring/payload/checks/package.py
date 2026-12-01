#!/usr/bin/env python3
"""Build or byte-verify the deterministic Palomar handoff archive."""
from pathlib import Path
import argparse
import gzip
import hashlib
import io
import tarfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDE_NAMES = {"submission.tar.gz", "submission.sha256", "manifest.sha256"}
EXCLUDE_PARTS = {"__pycache__", ".lake", "qa", "rendered"}
EXCLUDE_SUFFIXES = {".pyc", ".aux", ".log", ".out", ".fls", ".fdb_latexmk"}


def files():
    return sorted(p for p in ROOT.rglob("*") if p.is_file()
                  and p.name not in EXCLUDE_NAMES and p.suffix not in EXCLUDE_SUFFIXES
                  and not (set(p.relative_to(ROOT).parts) & EXCLUDE_PARTS))


def content():
    payload = {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in files()}
    manifest = "".join(f"{hashlib.sha256(data).hexdigest()}  {name}\n"
                       for name, data in payload.items())
    payload["manifest.sha256"] = manifest.encode()
    stream = io.BytesIO()
    with gzip.GzipFile(fileobj=stream, mode="wb", filename="", mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode="w") as tar:
            for name, data in payload.items():
                info = tarfile.TarInfo(name)
                info.size = len(data)
                info.mtime = 0
                info.mode = 0o644
                info.uid = info.gid = 0
                info.uname = info.gname = ""
                tar.addfile(info, io.BytesIO(data))
    return payload, manifest, stream.getvalue()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    payload, manifest, archive = content()
    digest = hashlib.sha256(archive).hexdigest()
    checksum = digest + "  submission.tar.gz\n"
    if args.check:
        assert (ROOT / "manifest.sha256").read_text() == manifest
        assert (ROOT / "submission.tar.gz").read_bytes() == archive
        assert (ROOT / "submission.sha256").read_text() == checksum
        with tarfile.open(ROOT / "submission.tar.gz", "r:gz") as tar:
            assert set(tar.getnames()) == set(payload)
            for name, data in payload.items():
                assert tar.extractfile(name).read() == data
    else:
        (ROOT / "manifest.sha256").write_text(manifest)
        (ROOT / "submission.tar.gz").write_bytes(archive)
        (ROOT / "submission.sha256").write_text(checksum)
    print(f"PASS: {len(payload)} archive members; sha256 {digest}")


if __name__ == "__main__":
    main()
