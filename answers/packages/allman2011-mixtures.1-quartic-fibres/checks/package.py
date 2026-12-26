#!/usr/bin/env python3
"""Create and verify the deterministic complete Palomar draft archive."""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "submission"
OMIT_DIRS = {"submission", ".lake", "__pycache__"}
OMIT_SUFFIXES = {".aux", ".log", ".out", ".pyc", ".olean", ".ilean", ".fls", ".fdb_latexmk"}
ROOT_FILES = {"README.md", "RESEARCH.md", "VERIFICATION.md", "SUBMISSION.md", ".gitignore", "LICENSE"}


def source_files():
    files = []
    for p in ROOT.rglob("*"):
        rel = p.relative_to(ROOT)
        if not p.is_file() or any(part in OMIT_DIRS for part in rel.parts):
            continue
        if p.suffix in OMIT_SUFFIXES or p.name.endswith(".synctex.gz"):
            continue
        if len(rel.parts) == 1 and p.name not in ROOT_FILES:
            continue
        if len(rel.parts) > 1 and rel.parts[0] not in {"docs", "checks", "lean"}:
            continue
        files.append((rel.as_posix(), p.read_bytes()))
    return sorted(files)


def main():
    files = source_files()
    manifest = {
        "question": "allman2011-mixtures.1",
        "result_status": "Partial",
        "formalization_status": "See README.md for the verified scope.",
        "prepared": "2026-11-29",
        "archive_root_project_path": "lean",
        "sha256": {name: hashlib.sha256(data).hexdigest() for name, data in files},
    }
    encoded = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode()
    OUTPUT.mkdir(exist_ok=True)
    (OUTPUT / "manifest.json").write_bytes(encoded)
    archive = OUTPUT / "palomar-package.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for name, data in [*files, ("manifest.json", encoded)]:
            info = zipfile.ZipInfo(name, date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        assert set(z.namelist()) == {name for name, _ in files} | {"manifest.json"}
        for name, data in files:
            assert z.read(name) == data, name
        assert z.read("manifest.json") == encoded
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    (OUTPUT / "archive.sha256").write_text(f"{digest}  palomar-package.zip\n")
    print(json.dumps({"source_files": len(files), "archive_members": len(files)+1,
                      "archive_bytes": archive.stat().st_size,
                      "archive_sha256": digest,
                      "byte_equality_verified": True}, indent=2))


if __name__ == "__main__":
    main()
