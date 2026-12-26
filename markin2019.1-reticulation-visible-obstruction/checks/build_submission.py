#!/usr/bin/env python3
"""Build or check a deterministic, self-contained source submission archive.

This performs byte-level packaging checks only. It never invokes Lean, Lake,
Comparator, a network service, or Palomar.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import io
from pathlib import Path
import tarfile

ROOT = Path(__file__).resolve().parent.parent
OUTPUT = ROOT / "submission"
GENERATED = {
    "submission/source.tar.gz",
    "submission/source.tar.gz.sha256",
    "submission/SHA256SUMS",
}
EXCLUDED_PARTS = {".git", ".lake", "__pycache__", ".venv"}
EXCLUDED_SUFFIXES = {
    ".aux", ".log", ".out", ".toc", ".pyc", ".pyo", ".fls", ".fdb_latexmk",
    ".olean", ".ilean", ".o", ".so", ".trace",
}


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def source_files() -> dict[str, bytes]:
    result = {}
    for path in sorted(ROOT.rglob("*")):
        rel = path.relative_to(ROOT).as_posix()
        if any(part in EXCLUDED_PARTS for part in path.relative_to(ROOT).parts):
            continue
        if rel in GENERATED or path.suffix in EXCLUDED_SUFFIXES:
            continue
        if path.is_symlink():
            raise ValueError(f"Symlink in submission sources: {rel}")
        if path.is_file():
            result[rel] = path.read_bytes()
    required = {
        "LICENSE", "README.md", "docs/paper.tex", "docs/paper.pdf",
        "lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json",
    }
    missing = required - result.keys()
    if missing:
        raise ValueError(f"Missing required files: {sorted(missing)}")
    if not any(x.endswith("/Challenge.lean") for x in result):
        raise ValueError("No Challenge module")
    if not any(x.endswith("/Solution.lean") for x in result):
        raise ValueError("No Solution module")
    if not any(x.endswith("/comparator.json") for x in result):
        raise ValueError("No Comparator configuration")
    if not any(x.endswith("/formalization.yaml") for x in result):
        raise ValueError("No formalization metadata")
    return result


def archive(files: dict[str, bytes]) -> bytes:
    raw = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode="w", format=tarfile.PAX_FORMAT) as tar:
            for name, data in files.items():
                item = tarfile.TarInfo(name)
                item.size = len(data)
                item.mode = 0o644
                item.mtime = 0
                item.uid = item.gid = 0
                item.uname = item.gname = ""
                tar.addfile(item, io.BytesIO(data))
    return raw.getvalue()


def verify_members(data: bytes, files: dict[str, bytes]) -> None:
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as tar:
        members = tar.getmembers()
        if [m.name for m in members] != list(files):
            raise ValueError("Archive file list differs from current source list")
        for member in members:
            if not member.isfile() or member.name.startswith("/") or ".." in Path(member.name).parts:
                raise ValueError(f"Unsafe archive member: {member.name}")
            stream = tar.extractfile(member)
            if stream is None or stream.read() != files[member.name]:
                raise ValueError(f"Archive bytes differ: {member.name}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify existing output without modifying it")
    args = parser.parse_args()
    files = source_files()
    data = archive(files)
    verify_members(data, files)
    sums = "".join(f"{digest(payload)}  {name}\n" for name, payload in files.items()).encode()
    archive_sum = f"{digest(data)}  source.tar.gz\n".encode()
    expected = {"source.tar.gz": data, "SHA256SUMS": sums, "source.tar.gz.sha256": archive_sum}
    if args.check:
        for name, payload in expected.items():
            if not (OUTPUT / name).is_file() or (OUTPUT / name).read_bytes() != payload:
                raise SystemExit(f"Outdated or absent submission/{name}; rerun this script")
    else:
        OUTPUT.mkdir(exist_ok=True)
        for name, payload in expected.items():
            (OUTPUT / name).write_bytes(payload)
    print(f"PASS: {len(files)} source files; archive bytes and SHA-256 manifest match")
    print(f"Archive SHA-256: {digest(data)}")
    print("Lean and Comparator were not run; no submission was made.")


if __name__ == "__main__":
    main()
