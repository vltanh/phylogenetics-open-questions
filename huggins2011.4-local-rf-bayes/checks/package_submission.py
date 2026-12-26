#!/usr/bin/env python3
"""Build or verify the deterministic, source-only Palomar handoff archive.

Run after rendering docs/paper.pdf. No Lean compilation or network access occurs.
The archive includes the manuscript, proofs, interfaces, checks, pins and license.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import io
from pathlib import Path
import tarfile

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "submission"
ARCHIVE = OUT / f"{ROOT.name}-palomar.tar.gz"
MANIFEST = OUT / "CONTENTS.sha256"
CHECKSUM = OUT / "SHA256SUMS"
EXCLUDED_PARTS = {".lake", "__pycache__", ".git", "submission"}
EXCLUDED_SUFFIXES = {".pyc", ".aux", ".log", ".out", ".fls", ".fdb_latexmk", ".synctex.gz"}


def source_files() -> list[Path]:
    return sorted(
        p for p in ROOT.rglob("*")
        if p.is_file()
        and not EXCLUDED_PARTS.intersection(p.relative_to(ROOT).parts)
        and not any(p.name.endswith(s) for s in EXCLUDED_SUFFIXES)
    )


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def payload() -> tuple[bytes, bytes]:
    paths = source_files()
    required = {"README.md", "LICENSE", "docs/paper.tex", "docs/paper.pdf",
                "lean/lakefile.toml", "lean/lake-manifest.json", "lean/lean-toolchain"}
    present = {p.relative_to(ROOT).as_posix() for p in paths}
    if missing := required - present:
        raise SystemExit(f"Missing required files: {sorted(missing)}")
    configs = list((ROOT / "lean/palomar").glob("*/comparator.json"))
    if len(configs) != 1:
        raise SystemExit("Expected exactly one Palomar project")
    for name in ("Challenge.lean", "Solution.lean", "formalization.yaml"):
        if not (configs[0].parent / name).is_file():
            raise SystemExit(f"Missing Palomar file: {name}")
    records = [(p.relative_to(ROOT).as_posix(), p.read_bytes()) for p in paths]
    manifest = "".join(f"{digest(data)}  {name}\n" for name, data in records).encode()
    records.append(("submission/CONTENTS.sha256", manifest))
    buffer = io.BytesIO()
    with gzip.GzipFile(filename="", fileobj=buffer, mode="wb", mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode="w", format=tarfile.PAX_FORMAT) as archive:
            for name, data in sorted(records):
                info = tarfile.TarInfo(f"{ROOT.name}/{name}")
                info.size = len(data)
                info.mode = 0o644
                info.mtime = 0
                archive.addfile(info, io.BytesIO(data))
    return buffer.getvalue(), manifest


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Check the existing archive against current sources")
    args = parser.parse_args()
    archive, manifest = payload()
    checksum = f"{digest(archive)}  {ARCHIVE.name}\n".encode()
    if args.check:
        for path, expected in ((ARCHIVE, archive), (MANIFEST, manifest), (CHECKSUM, checksum)):
            if not path.is_file() or path.read_bytes() != expected:
                raise SystemExit(f"Archive is missing or stale: {path.relative_to(ROOT)}")
        print(f"PASS: archive and source hashes match ({len(source_files())} files)")
    else:
        OUT.mkdir(exist_ok=True)
        ARCHIVE.write_bytes(archive)
        MANIFEST.write_bytes(manifest)
        CHECKSUM.write_bytes(checksum)
        print(f"Created {ARCHIVE.relative_to(ROOT)} ({len(archive)} bytes)")
        print(checksum.decode().strip())


if __name__ == "__main__":
    main()
