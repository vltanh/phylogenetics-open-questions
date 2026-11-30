#!/usr/bin/env python3
"""Rebuild deterministic Palomar source archives; this performs no Lean checks."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import shutil
import zipfile

from check_hardness_round2 import PACKAGES, ROOT, package_directory

EXCLUDED_SUFFIXES = {".aux", ".log", ".out", ".toc", ".fdb_latexmk", ".fls", ".pyc", ".olean", ".ilean"}
EXCLUDED_NAMES = {"submission.zip", "PACKAGE_MANIFEST.json", ".DS_Store"}


def included(path: Path, package: Path) -> bool:
    rel = path.relative_to(package)
    return (path.is_file() and not ({".lake", "__pycache__", "tmp", ".git"} & set(rel.parts))
            and path.suffix not in EXCLUDED_SUFFIXES and path.name not in EXCLUDED_NAMES)


def build(name: str) -> None:
    package = package_directory(name)
    shutil.copyfile(ROOT / "docs/LICENSE", package / "LICENSE")
    files = sorted(path for path in package.rglob("*") if included(path, package))
    manifest = {
        "package": name,
        "verification": {
            "kind": "manually-reviewed draft with static source and finite reference checks",
            "lean_compiled": False,
            "kernel_checked": False,
            "comparator_run": False,
            "submission_made": False,
        },
        "sha256": {str(path.relative_to(package)): hashlib.sha256(path.read_bytes()).hexdigest()
                   for path in files},
    }
    manifest_path = package / "PACKAGE_MANIFEST.json"
    manifest_path.write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n")
    with zipfile.ZipFile(package / "submission.zip", "w", compression=zipfile.ZIP_DEFLATED) as archive:
        for path in sorted([*files, manifest_path]):
            member = (Path(package.name) / path.relative_to(package)).as_posix()
            entry = zipfile.ZipInfo(member, (2026, 11, 29, 0, 0, 0))
            entry.compress_type = zipfile.ZIP_DEFLATED
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, path.read_bytes())
    print(f"{name}: packaged {len(files)} files plus manifest")


if __name__ == "__main__":
    for name in PACKAGES:
        build(name)
