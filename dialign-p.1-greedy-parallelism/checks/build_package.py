#!/usr/bin/env python3
"""Build/check a deterministic source submission archive; never invokes Lean."""
import argparse
import hashlib
import io
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = "palomar-submission.zip"
MANIFEST = "MANIFEST.sha256"
ARCHIVE_HASH = "PALOMAR.sha256"
EXCLUDED_DIRS = {"__pycache__", ".lake", ".git", "tmp", "build"}
EXCLUDED_SUFFIXES = {".pyc", ".aux", ".log", ".out", ".toc", ".fls", ".fdb_latexmk"}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def payload():
    result = {}
    for path in sorted(ROOT.rglob("*")):
        if not path.is_file():
            continue
        rel = path.relative_to(ROOT)
        if any(p in EXCLUDED_DIRS for p in rel.parts):
            continue
        if rel.as_posix() in {ARCHIVE, MANIFEST, ARCHIVE_HASH}:
            continue
        if path.suffix in EXCLUDED_SUFFIXES or path.name.endswith(".synctex.gz"):
            continue
        result[rel.as_posix()] = path.read_bytes()
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    files = payload()
    manifest = "".join(f"{sha256(data)}  {name}\n" for name, data in files.items()).encode()
    archived = dict(files, **{MANIFEST: manifest})
    if args.check:
        assert (ROOT / MANIFEST).read_bytes() == manifest, "stale source manifest"
        data = (ROOT / ARCHIVE).read_bytes()
        expected_hash = f"{sha256(data)}  {ARCHIVE}\n"
        assert (ROOT / ARCHIVE_HASH).read_text() == expected_hash, "archive hash mismatch"
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            expected_names = {f"{ROOT.name}/{name}" for name in archived}
            assert set(z.namelist()) == expected_names, "archive member mismatch"
            assert z.testzip() is None, "corrupt archive"
            for name, content in archived.items():
                assert z.read(f"{ROOT.name}/{name}") == content, f"stale archive file: {name}"
        print(f"PASS: {len(files)} payload files; source and archive hashes agree")
        return
    (ROOT / MANIFEST).write_bytes(manifest)
    with zipfile.ZipFile(ROOT / ARCHIVE, "w", compression=zipfile.ZIP_DEFLATED,
                         compresslevel=9) as z:
        for name, data in sorted(archived.items()):
            info = zipfile.ZipInfo(f"{ROOT.name}/{name}", (2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    data = (ROOT / ARCHIVE).read_bytes()
    (ROOT / ARCHIVE_HASH).write_text(f"{sha256(data)}  {ARCHIVE}\n")
    print(f"Built {ARCHIVE}: {len(files)} payload files, {len(data)} bytes, SHA256 {sha256(data)}")


if __name__ == "__main__":
    main()
