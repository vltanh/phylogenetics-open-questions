#!/usr/bin/env python3
"""Build/check the deterministic path-preserving Palomar handoff archive."""
import argparse
import hashlib
import io
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parent.parent
EXCLUDED_NAMES = {"submission.zip", "submission.sha256", "SHA256SUMS"}
EXCLUDED_PARTS = {".git", ".lake", "__pycache__"}
EXCLUDED_SUFFIXES = {".pyc", ".aux", ".log", ".out", ".toc", ".fls", ".fdb_latexmk", ".synctex.gz"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def render():
    files = {}
    for path in sorted(ROOT.rglob("*")):
        if not path.is_file():
            continue
        rel = path.relative_to(ROOT)
        if path.name in EXCLUDED_NAMES or any(p in EXCLUDED_PARTS for p in rel.parts):
            continue
        if path.suffix in EXCLUDED_SUFFIXES or path.name.endswith(".synctex.gz"):
            continue
        if path.is_symlink():
            raise ValueError(f"Unexpected source symlink: {rel}")
        files[rel.as_posix()] = path.read_bytes()
    manifest = "".join(f"{digest(data)}  {name}\n" for name, data in files.items()).encode()
    files["SHA256SUMS"] = manifest
    stream = io.BytesIO()
    with zipfile.ZipFile(stream, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for name in sorted(files):
            info = zipfile.ZipInfo(f"{ROOT.name}/{name}", date_time=(1980, 1, 1, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            z.writestr(info, files[name], compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    archive = stream.getvalue()
    checksum = (digest(archive) + "  submission.zip\n").encode()
    return manifest, archive, checksum, len(files)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    manifest, archive, checksum, count = render()
    outputs = {"SHA256SUMS": manifest, "submission.zip": archive, "submission.sha256": checksum}
    for name, data in outputs.items():
        path = ROOT / name
        if args.check:
            if not path.exists() or path.read_bytes() != data:
                raise SystemExit(f"Stale or non-reproducible artifact: {name}")
        else:
            path.write_bytes(data)
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        assert z.testzip() is None
        assert len(z.namelist()) == count
    print(f"PASS: {count} archived payload files, exact source bytes and deterministic ZIP")
    print(checksum.decode().strip())


if __name__ == "__main__":
    main()
