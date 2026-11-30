#!/usr/bin/env python3
"""Build a deterministic, source-only Palomar review archive (no Lean execution)."""
from __future__ import annotations
import hashlib
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
GENERATED = {"submission.zip", "submission.zip.sha256", "MANIFEST.sha256"}
EXCLUDED_DIRS = {".git", ".lake", "__pycache__", ".pytest_cache", "pdf-render"}
EXCLUDED_SUFFIXES = {".aux", ".log", ".out", ".toc", ".fls", ".fdb_latexmk", ".synctex.gz", ".pyc"}


def payload():
    for path in sorted(ROOT.rglob("*")):
        if not path.is_file():
            continue
        rel = path.relative_to(ROOT)
        if any(part in EXCLUDED_DIRS for part in rel.parts):
            continue
        if str(rel) in GENERATED or any(path.name.endswith(suffix) for suffix in EXCLUDED_SUFFIXES):
            continue
        yield rel, path.read_bytes()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    assert (ROOT / "docs/paper.pdf").is_file(), "Render the final manuscript before packaging"
    entries = list(payload())
    manifest = "".join(f"{digest(data)}  {rel.as_posix()}\n" for rel, data in entries)
    (ROOT / "MANIFEST.sha256").write_text(manifest)
    archive = ROOT / "submission.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as output:
        for rel, data in entries + [(Path("MANIFEST.sha256"), manifest.encode())]:
            info = zipfile.ZipInfo(f"{ROOT.name}/{rel.as_posix()}", (2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            output.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    archive_sha = digest(archive.read_bytes())
    (ROOT / "submission.zip.sha256").write_text(f"{archive_sha}  submission.zip\n")
    with zipfile.ZipFile(archive) as packed:
        assert packed.testzip() is None
        assert len(packed.namelist()) == len(entries) + 1
        for rel, data in entries:
            assert packed.read(f"{ROOT.name}/{rel.as_posix()}") == data
        assert packed.read(f"{ROOT.name}/MANIFEST.sha256") == manifest.encode()
    print(f"Verified {len(entries)} source files; SHA-256 {archive_sha}")


if __name__ == "__main__":
    main()
