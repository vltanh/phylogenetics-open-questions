#!/usr/bin/env python3
"""Build or check the deterministic, repository-shaped Palomar source archive."""
from __future__ import annotations

import argparse
import gzip
import hashlib
import io
from pathlib import Path
import tarfile

ROOT = Path(__file__).resolve().parents[1]
REPO = next((p for p in ROOT.parents if (p / "LICENSE").is_file()), ROOT)
ARCHIVE = ROOT / "submission.tar.gz"
MANIFEST = ROOT / "submission-manifest.sha256"
CHECKSUM = ROOT / "submission.tar.gz.sha256"
GENERATED = {ARCHIVE, MANIFEST, CHECKSUM}
SKIP_DIRS = {".git", ".lake", "__pycache__", "qa", "tmp", "rendered"}
SKIP_SUFFIXES = {".aux", ".log", ".out", ".fls", ".fdb_latexmk", ".pyc", ".synctex.gz"}


def payload() -> dict[str, bytes]:
    files = {"LICENSE": (REPO / "LICENSE").read_bytes()}
    for path in sorted(ROOT.rglob("*")):
        relative = path.relative_to(ROOT)
        if not path.is_file() or path in GENERATED:
            continue
        if any(part in SKIP_DIRS for part in relative.parts):
            continue
        if path.suffix in SKIP_SUFFIXES:
            continue
        if path.is_symlink():
            raise ValueError(f"unexpected symlink: {relative}")
        files[f"{ROOT.name}/{relative.as_posix()}"] = path.read_bytes()
    return files


def build() -> tuple[bytes, bytes, bytes, int]:
    files = payload()
    manifest = "".join(
        f"{hashlib.sha256(data).hexdigest()}  {name}\n"
        for name, data in sorted(files.items())
    ).encode()
    files[f"{ROOT.name}/{MANIFEST.name}"] = manifest
    buf = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=buf, mtime=0) as compressed:
        with tarfile.open(fileobj=compressed, mode="w", format=tarfile.USTAR_FORMAT) as archive:
            for name, data in sorted(files.items()):
                info = tarfile.TarInfo(name)
                info.size = len(data)
                info.mtime = 0
                info.uid = info.gid = 0
                info.uname = info.gname = ""
                info.mode = 0o644
                archive.addfile(info, io.BytesIO(data))
    data = buf.getvalue()
    checksum = f"{hashlib.sha256(data).hexdigest()}  {ARCHIVE.name}\n".encode()
    return data, manifest, checksum, len(files)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    archive, manifest, checksum, count = build()
    expected = [(ARCHIVE, archive), (MANIFEST, manifest), (CHECKSUM, checksum)]
    if args.check:
        for path, data in expected:
            if not path.exists() or path.read_bytes() != data:
                raise SystemExit(f"Rebuild the archive to synchronize {path.name}")
        with tarfile.open(ARCHIVE, "r:gz") as saved:
            stored = {entry.name: saved.extractfile(entry).read() for entry in saved.getmembers()}
        wanted = payload()
        wanted[f"{ROOT.name}/{MANIFEST.name}"] = manifest
        if stored != wanted:
            raise SystemExit("archive payload differs from the source tree")
        print(f"deterministic archive and all {count} payload files match")
    else:
        for path, data in expected:
            path.write_bytes(data)
        print(f"built {ARCHIVE.name}: {count} payload files")
        print(checksum.decode().strip())


if __name__ == "__main__":
    main()
