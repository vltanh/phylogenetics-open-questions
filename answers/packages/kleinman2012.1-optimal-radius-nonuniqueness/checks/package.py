#!/usr/bin/env python3
"""Build a deterministic, self-contained submission ZIP without running Lean."""

from __future__ import annotations

import hashlib
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "submission/palomar-submission.zip"
MANIFEST = ROOT / "submission/MANIFEST.sha256"
ARCHIVE_HASH = ROOT / "submission/archive.sha256"
GENERATED = {ARCHIVE, MANIFEST, ARCHIVE_HASH}
SKIP_DIRS = {".git", ".lake", "__pycache__"}
SKIP_SUFFIXES = {".pyc", ".aux", ".fls", ".log", ".out", ".fdb_latexmk"}


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def payload_paths() -> list[Path]:
    paths = []
    for path in ROOT.rglob("*"):
        rel = path.relative_to(ROOT)
        if path in GENERATED or any(part in SKIP_DIRS for part in rel.parts):
            continue
        if path.suffix in SKIP_SUFFIXES or not path.is_file():
            continue
        if path.is_symlink():
            raise ValueError(f"Symlink not allowed in submission: {rel}")
        paths.append(path)
    return sorted(paths, key=lambda p: p.relative_to(ROOT).as_posix())


def manifest_text(paths: list[Path]) -> str:
    return "".join(
        f"{digest(path.read_bytes())}  {path.relative_to(ROOT).as_posix()}\n"
        for path in paths
    )


def main() -> None:
    paths = payload_paths()
    MANIFEST.write_text(manifest_text(paths), encoding="utf-8")
    entries = sorted([*paths, MANIFEST], key=lambda p: p.relative_to(ROOT).as_posix())
    with zipfile.ZipFile(ARCHIVE, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
        for path in entries:
            name = f"{ROOT.name}/{path.relative_to(ROOT).as_posix()}"
            info = zipfile.ZipInfo(name, date_time=(2026, 11, 29, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            zf.writestr(info, path.read_bytes(), compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    archive_hash = digest(ARCHIVE.read_bytes())
    ARCHIVE_HASH.write_text(f"{archive_hash}  {ARCHIVE.name}\n", encoding="utf-8")
    print(f"Archived {len(paths)} payload files plus the manifest: {ARCHIVE.name}")
    print(f"SHA-256 {archive_hash}")


if __name__ == "__main__":
    main()
