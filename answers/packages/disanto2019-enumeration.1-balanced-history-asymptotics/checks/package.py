#!/usr/bin/env python3
"""Rebuild the deterministic submission archive and SHA-256 manifests."""
from pathlib import Path
import hashlib
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDE = {"submission.zip", "submission.sha256", "MANIFEST.sha256"}


def source_files():
    for path in sorted(ROOT.rglob("*")):
        relative = path.relative_to(ROOT)
        if not path.is_file() or path.name in EXCLUDE:
            continue
        if any(part in {".lake", "__pycache__"} for part in relative.parts):
            continue
        if path.suffix in {".pyc", ".aux", ".log", ".out", ".toc", ".fls", ".fdb_latexmk"}:
            continue
        yield path


def main():
    paths = list(source_files())
    manifest = ROOT / "MANIFEST.sha256"
    manifest.write_text("".join(
        hashlib.sha256(path.read_bytes()).hexdigest()
        + "  " + path.relative_to(ROOT).as_posix() + "\n"
        for path in paths
    ))
    paths.append(manifest)
    archive = ROOT / "submission.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as output:
        for path in sorted(paths):
            entry = zipfile.ZipInfo(
                ROOT.name + "/" + path.relative_to(ROOT).as_posix(),
                (2026, 11, 29, 0, 0, 0),
            )
            entry.compress_type = zipfile.ZIP_DEFLATED
            entry.external_attr = 0o100644 << 16
            output.writestr(entry, path.read_bytes())
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    (ROOT / "submission.sha256").write_text(digest + "  submission.zip\n")
    print(f"Archive entries: {len(paths)}; SHA-256: {digest}")


if __name__ == "__main__":
    main()
