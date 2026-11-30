#!/usr/bin/env python3
"""Build a deterministic source archive; no publication or submission is performed."""
import hashlib
import json
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "palomar-submission.zip"
EXCLUDED_SUFFIXES = {".aux", ".log", ".out", ".pyc", ".zip"}
EXCLUDED_PARTS = {"__pycache__", ".lake", "rendered"}


def main():
    files = sorted(p for p in ROOT.rglob("*") if p.is_file()
                   and p.suffix not in EXCLUDED_SUFFIXES
                   and not EXCLUDED_PARTS.intersection(p.relative_to(ROOT).parts)
                   and p.name != ".gitignore")
    manifest = {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                for p in files}
    with zipfile.ZipFile(DEST, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for path in files:
            name = str(path.relative_to(ROOT))
            info = zipfile.ZipInfo(name, date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, path.read_bytes())
        info = zipfile.ZipInfo("ARCHIVE_SHA256.json", date_time=(2026, 11, 29, 0, 0, 0))
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = 0o100644 << 16
        archive.writestr(info, json.dumps(manifest, indent=2) + "\n")
    with zipfile.ZipFile(DEST) as archive:
        assert archive.testzip() is None
        expected = json.loads(archive.read("ARCHIVE_SHA256.json"))
        for name, digest in expected.items():
            assert hashlib.sha256(archive.read(name)).hexdigest() == digest
        assert all(not set(Path(n).parts).intersection(EXCLUDED_PARTS) for n in archive.namelist())
        assert all(Path(n).suffix not in EXCLUDED_SUFFIXES for n in archive.namelist())
    print(json.dumps({"archive": str(DEST), "source_files": len(files),
                      "bytes": DEST.stat().st_size, "sha256": hashlib.sha256(DEST.read_bytes()).hexdigest(),
                      "zip_integrity": "passed", "member_hashes": "passed",
                      "submitted": False}, indent=2))


if __name__ == "__main__":
    main()
