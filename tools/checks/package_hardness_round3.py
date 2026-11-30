#!/usr/bin/env python3
"""Create or verify reproducible source archives; this does not compile Lean."""
from __future__ import annotations

import argparse
import gzip
import hashlib
import io
from pathlib import Path
import tarfile

ROOT = Path(__file__).resolve().parents[2]
DEFAULTS = (
    "pevzner1992.2-one-letter-star-hardness",
    "jansson2012-complexity.6-common-outgroup",
    "wawerka2021.2-switching-pruning",
)
SKIP_DIRS = {".git", ".lake", "__pycache__", "submission"}
SKIP_SUFFIXES = {".aux", ".log", ".out", ".toc", ".pyc", ".olean", ".ilean"}


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sources(directory: Path) -> dict[str, bytes]:
    result = {}
    for path in sorted(directory.rglob("*")):
        relative = path.relative_to(directory)
        if (not path.is_file() or any(p in SKIP_DIRS for p in relative.parts)
                or path.suffix in SKIP_SUFFIXES):
            continue
        result[relative.as_posix()] = path.read_bytes()
    return result


def manifest(files: dict[str, bytes]) -> bytes:
    return "".join(f"{digest(data)}  {name}\n" for name, data in files.items()).encode()


def create(directory: Path) -> None:
    files = sources(directory)
    if not files or "docs/paper.pdf" not in files:
        raise ValueError(f"Incomplete package: {directory.name}")
    dest = directory / "submission"
    dest.mkdir(exist_ok=True)
    sums = manifest(files)
    (dest / "SHA256SUMS").write_bytes(sums)
    members = dict(files)
    members["submission/SHA256SUMS"] = sums
    buf = io.BytesIO()
    with gzip.GzipFile(fileobj=buf, mode="wb", filename="", mtime=0) as compressed:
        with tarfile.open(fileobj=compressed, mode="w") as archive:
            for name, data in sorted(members.items()):
                info = tarfile.TarInfo(f"{directory.name}/{name}")
                info.size, info.mode, info.mtime = len(data), 0o644, 0
                archive.addfile(info, io.BytesIO(data))
    content = buf.getvalue()
    (dest / "source.tar.gz").write_bytes(content)
    (dest / "source.tar.gz.sha256").write_text(f"{digest(content)}  source.tar.gz\n")


def verify(directory: Path) -> None:
    files = sources(directory)
    dest = directory / "submission"
    sums = manifest(files)
    assert (dest / "SHA256SUMS").read_bytes() == sums, "Stale source checksums"
    archive_bytes = (dest / "source.tar.gz").read_bytes()
    assert (dest / "source.tar.gz.sha256").read_text() == (
        f"{digest(archive_bytes)}  source.tar.gz\n"), "Archive checksum mismatch"
    expected = {f"{directory.name}/{name}": data for name, data in files.items()}
    expected[f"{directory.name}/submission/SHA256SUMS"] = sums
    with tarfile.open(fileobj=io.BytesIO(archive_bytes), mode="r:gz") as archive:
        members = archive.getmembers()
        assert len(members) == len(expected), "Unexpected archive member count"
        assert {member.name for member in members} == set(expected), "Unexpected archive paths"
        for member in members:
            assert member.isfile() and member.mode == 0o644 and member.mtime == 0
            extracted = archive.extractfile(member)
            assert extracted is not None and extracted.read() == expected[member.name]
    print(f"{directory.name}: {len(files)} source files, archive and checksums match")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("directories", nargs="*")
    args = parser.parse_args()
    for name in args.directories or DEFAULTS:
        directory = ROOT / "drafts" / name
        if not args.verify:
            create(directory)
        verify(directory)
