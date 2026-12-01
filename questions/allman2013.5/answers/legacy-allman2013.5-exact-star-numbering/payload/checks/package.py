#!/usr/bin/env python3
"""Build a deterministic submission archive without caches or build products."""
import hashlib
import json
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parent.parent
EXCLUDED_PARTS = {".lake", "__pycache__"}
EXCLUDED_NAMES = {"submission.zip", "submission.zip.sha256", "MANIFEST.sha256"}
EXCLUDED_SUFFIXES = {".aux", ".log", ".out", ".pyc", ".toc", ".synctex.gz"}


def files():
    return sorted(p for p in ROOT.rglob("*") if p.is_file()
                  and not EXCLUDED_PARTS.intersection(p.relative_to(ROOT).parts)
                  and p.name not in EXCLUDED_NAMES and p.suffix not in EXCLUDED_SUFFIXES)


def main():
    paths = files()
    manifest = "".join(hashlib.sha256(p.read_bytes()).hexdigest() + "  " + p.relative_to(ROOT).as_posix() + "\n" for p in paths)
    (ROOT / "MANIFEST.sha256").write_text(manifest)
    paths.append(ROOT / "MANIFEST.sha256")
    paths.sort()
    archive = ROOT / "submission.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in paths:
            info = zipfile.ZipInfo(p.relative_to(ROOT).as_posix(), date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, p.read_bytes(), compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        for line in z.read("MANIFEST.sha256").decode().splitlines():
            digest, name = line.split("  ", 1)
            assert hashlib.sha256(z.read(name)).hexdigest() == digest
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    (ROOT / "submission.zip.sha256").write_text(digest + "  submission.zip\n")
    print(json.dumps({"archive": "submission.zip", "entries": len(paths),
                      "bytes": archive.stat().st_size, "sha256": digest,
                      "integrity": "ZIP CRC and all content hashes passed"}, indent=2))


if __name__ == "__main__":
    main()
