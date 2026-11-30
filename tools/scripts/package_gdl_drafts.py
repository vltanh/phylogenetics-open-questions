#!/usr/bin/env python3
"""Build reproducible, source-only Palomar archives for research directories.

Usage: python tools/scripts/package_gdl_drafts.py QUESTION_DIRECTORY [...]
Dependencies are pinned, not vendored. Each archive retains the reference
layout; the Lake project is in <question-directory>/lean/.
"""

from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import zipfile


EXCLUDED_PARTS = {".git", ".lake", "__pycache__", ".pytest_cache"}
EXCLUDED_NAMES = {"palomar-submission.zip", "submission.sha256", "manifest.sha256"}
ALLOWED_SUFFIXES = {".lean", ".md", ".py", ".json", ".toml", ".yaml", ".tex", ".pdf"}
ALLOWED_NAMES = {"LICENSE", "lean-toolchain", ".gitignore"}
TIMESTAMP = (2026, 11, 29, 0, 0, 0)


def eligible(path: Path, root: Path) -> bool:
    relative = path.relative_to(root)
    return (
        path.is_file()
        and not path.is_symlink()
        and not (set(relative.parts) & EXCLUDED_PARTS)
        and path.name not in EXCLUDED_NAMES
        and (path.suffix in ALLOWED_SUFFIXES or path.name in ALLOWED_NAMES)
    )


def package(root: Path) -> None:
    root = root.resolve()
    required = ["README.md", "SUBMISSION.md", "LICENSE", "docs/paper.pdf",
                "docs/paper.tex", "lean/lakefile.toml", "lean/lake-manifest.json",
                "lean/lean-toolchain", "checks/package_verification.json"]
    for relative in required:
        if not (root / relative).is_file():
            raise ValueError(f"Missing required file: {root / relative}")
    if len(list((root / "lean/palomar").glob("*/formalization.yaml"))) != 1:
        raise ValueError(f"Expected one submission metadata file in {root}")
    files = sorted(p for p in root.rglob("*") if eligible(p, root))
    manifest = root / "manifest.sha256"
    manifest.write_text("".join(
        f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(root).as_posix()}\n"
        for p in files
    ))
    files.append(manifest)
    archive = root / "palomar-submission.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED,
                         compresslevel=9) as zf:
        for path in sorted(files):
            entry = zipfile.ZipInfo(
                f"{root.name}/{path.relative_to(root).as_posix()}", TIMESTAMP
            )
            entry.compress_type = zipfile.ZIP_DEFLATED
            entry.external_attr = 0o100644 << 16
            zf.writestr(entry, path.read_bytes(), compresslevel=9)
    with zipfile.ZipFile(archive) as zf:
        if zf.testzip() is not None:
            raise ValueError(f"Archive integrity failed: {archive}")
        for path in files:
            entry = f"{root.name}/{path.relative_to(root).as_posix()}"
            if zf.read(entry) != path.read_bytes():
                raise ValueError(f"Archive/source mismatch: {path}")
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    (root / "submission.sha256").write_text(f"{digest}  palomar-submission.zip\n")
    print(f"{root.name}: {len(files)} files, {archive.stat().st_size} bytes, sha256 {digest}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directories", nargs="+", type=Path)
    for directory in parser.parse_args().directories:
        package(directory)


if __name__ == "__main__":
    main()
