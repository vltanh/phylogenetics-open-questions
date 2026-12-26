#!/usr/bin/env python3
"""Build and verify a deterministic, isolated research submission archive."""
from pathlib import Path
import argparse
import hashlib
import json
import zipfile

EXCLUDED_NAMES = {
    "submission.zip", "submission.zip.sha256", "MANIFEST.sha256",
    ".DS_Store",
}
EXCLUDED_PARTS = {".git", ".lake", "__pycache__", "renders", "rendered"}
EXCLUDED_SUFFIXES = {".aux", ".log", ".out", ".toc", ".fls", ".fdb_latexmk", ".pyc"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", nargs="?", type=Path,
                        help="question directory (defaults to this script's parent package)")
    args = parser.parse_args()
    root = (args.package or Path(__file__).resolve().parents[1]).resolve()
    candidates = [directory / "LICENSE" for directory in root.parents]
    candidates.append(root.parent.parent / "docs" / "LICENSE")
    licence = next((path for path in candidates if path.is_file()), None)
    if licence is None:
        raise SystemExit("The repository LICENSE is required in a package ancestor or under docs/.")
    files = {"LICENSE": licence.read_bytes()}
    for path in sorted(root.rglob("*")):
        rel = path.relative_to(root)
        if any(part in EXCLUDED_PARTS for part in rel.parts):
            continue
        if path.is_symlink():
            raise SystemExit(f"Submission sources may not be symlinks: {rel}")
        if not path.is_file() or path.name in EXCLUDED_NAMES:
            continue
        if path.suffix in EXCLUDED_SUFFIXES or path.name.endswith(".synctex.gz"):
            continue
        files[f"{root.name}/{rel.as_posix()}"] = path.read_bytes()
    manifest = "".join(f"{digest(data)}  {name}\n" for name, data in sorted(files.items()))
    (root / "MANIFEST.sha256").write_text(manifest, encoding="utf-8")
    files[f"{root.name}/MANIFEST.sha256"] = manifest.encode()
    archive = root / "submission.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as out:
        for name, data in sorted(files.items()):
            info = zipfile.ZipInfo(name, (2000, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            out.writestr(info, data)
    checksum = digest(archive.read_bytes())
    (root / "submission.zip.sha256").write_text(f"{checksum}  submission.zip\n", encoding="utf-8")
    with zipfile.ZipFile(archive) as src:
        if set(src.namelist()) != set(files):
            raise AssertionError("Archive member mismatch")
        for name, data in files.items():
            if src.read(name) != data:
                raise AssertionError(f"Archive byte mismatch: {name}")
    print(json.dumps({"package": root.name, "members": len(files),
                      "archive_bytes": archive.stat().st_size,
                      "archive_sha256": checksum, "archive_integrity": "passed"}, indent=2))


if __name__ == "__main__":
    main()
