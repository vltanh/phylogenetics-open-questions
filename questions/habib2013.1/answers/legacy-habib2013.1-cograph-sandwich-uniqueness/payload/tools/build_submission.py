#!/usr/bin/env python3
"""Create/check the deterministic, self-contained research submission archive."""
import argparse
import hashlib
from io import BytesIO
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "submission.zip"
MANIFEST = ROOT / "source-manifest.sha256"


def source_paths():
    allowed_suffixes = {".md", ".tex", ".pdf", ".lean", ".toml", ".json", ".yaml", ".py"}
    for path in sorted(ROOT.rglob("*")):
        if not path.is_file():
            continue
        rel = path.relative_to(ROOT)
        if any(part in {".lake", "__pycache__", "tmp", ".git"} for part in rel.parts):
            continue
        if path in {ARCHIVE, MANIFEST}:
            continue
        if path.suffix in allowed_suffixes or path.name in {"LICENSE", "lean-toolchain", ".gitignore"}:
            yield path


def content():
    files = {str(p.relative_to(ROOT)): p.read_bytes() for p in source_paths()}
    manifest = "".join(f"{hashlib.sha256(data).hexdigest()}  {name}\n"
                       for name, data in files.items())
    files[MANIFEST.name] = manifest.encode()
    stream = BytesIO()
    with zipfile.ZipFile(stream, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for name, data in sorted(files.items()):
            entry = zipfile.ZipInfo(ROOT.name + "/" + name, date_time=(1980, 1, 1, 0, 0, 0))
            entry.compress_type = zipfile.ZIP_DEFLATED
            entry.external_attr = 0o644 << 16
            archive.writestr(entry, data)
    return manifest, stream.getvalue(), len(files)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    manifest, archive, count = content()
    if args.check:
        assert MANIFEST.read_text() == manifest, "Source manifest is stale"
        assert ARCHIVE.read_bytes() == archive, "Submission archive is stale"
        print(f"Checked {count} archived files and exact source hashes.")
    else:
        MANIFEST.write_text(manifest)
        ARCHIVE.write_bytes(archive)
        print(f"Created {ARCHIVE.name}: {count} files, {len(archive)} bytes.")


if __name__ == "__main__":
    main()
