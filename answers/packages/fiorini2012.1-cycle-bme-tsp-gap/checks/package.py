#!/usr/bin/env python3
"""Create or verify the deterministic, self-contained submission archive.

The external SHA-256 manifest covers every archived file. It and the archive
are excluded from the archive to avoid self-referential checksums.
"""
import argparse
import gzip
import hashlib
import io
from pathlib import Path
import tarfile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "submission.tar.gz"
MANIFEST = ROOT / "submission-manifest.sha256"
SKIP_PARTS = {".git", ".lake", "__pycache__"}
SKIP_SUFFIXES = {".aux", ".log", ".out", ".fls", ".fdb_latexmk", ".pyc"}


def members():
    result = []
    for path in sorted(ROOT.rglob("*")):
        relative = path.relative_to(ROOT)
        if any(part in SKIP_PARTS for part in relative.parts):
            continue
        if path in (ARCHIVE, MANIFEST) or path.suffix in SKIP_SUFFIXES:
            continue
        if path.is_symlink():
            raise ValueError(f"unexpected symlink: {relative}")
        if path.is_file():
            result.append((f"{ROOT.name}/{relative.as_posix()}", path.read_bytes()))
    return result


def build():
    files = members()
    manifest = "".join(
        f"{hashlib.sha256(data).hexdigest()}  {name}\n" for name, data in files
    )
    output = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=output, mtime=0) as compressed:
        with tarfile.open(fileobj=compressed, mode="w", format=tarfile.USTAR_FORMAT) as tar:
            for name, data in files:
                info = tarfile.TarInfo(name)
                info.size = len(data)
                info.mtime = 0
                info.mode = 0o644
                info.uid = info.gid = 0
                info.uname = info.gname = ""
                tar.addfile(info, io.BytesIO(data))
    return files, manifest, output.getvalue()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    files, manifest, archive = build()
    if args.check:
        assert MANIFEST.read_text() == manifest, "manifest drift"
        assert ARCHIVE.read_bytes() == archive, "archive drift"
        with tarfile.open(ARCHIVE, "r:gz") as tar:
            assert [(m.name, tar.extractfile(m).read()) for m in tar] == files
        print(f"PASS: deterministic archive and manifest, {len(files)} source files")
    else:
        MANIFEST.write_text(manifest)
        ARCHIVE.write_bytes(archive)
        print(f"Packaged {len(files)} source files, {len(archive)} bytes")
    print("Archive SHA-256:", hashlib.sha256(archive).hexdigest())


if __name__ == "__main__":
    main()
