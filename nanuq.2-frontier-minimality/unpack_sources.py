#!/usr/bin/env python3
"""Unpack the complete committed, text-only NANUQ.2 research source bundle."""
from pathlib import Path
import tarfile
root=Path(__file__).resolve().parent
with tarfile.open(root/"core_sources.tar.xz","r:xz") as archive:
    for member in archive:
        dest=(root/member.name).resolve()
        if root.resolve() not in dest.parents:
            raise ValueError("Archive escapes target question directory")
    archive.extractall(root,filter="data")
print("Unpacked exact checkers, Lean/Palomar draft, and metadata. Read docs/paper.md; full PDF/TeX delivered separately.")
