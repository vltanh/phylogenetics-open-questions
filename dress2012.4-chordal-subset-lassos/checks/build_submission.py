#!/usr/bin/env python3
"""Build a deterministic one-question submission archive with source hashes."""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "submission"
HASH_FILE = ROOT / "checks/source_hashes.json"


def included(path):
    relative = path.relative_to(ROOT)
    return (path.is_file() and relative.parts[0] != "submission"
            and "__pycache__" not in relative.parts and ".lake" not in relative.parts
            and path.suffix not in {".pyc", ".aux", ".log", ".out"}
            and path != HASH_FILE)


def main():
    sources = sorted((p for p in ROOT.rglob("*") if included(p)), key=lambda p: str(p.relative_to(ROOT)))
    hashes = {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
    HASH_FILE.write_text(json.dumps(hashes, indent=2) + "\n")
    sources.append(HASH_FILE)
    DEST.mkdir(exist_ok=True)
    archive = DEST / (ROOT.name + "-palomar.zip")
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for path in sorted(sources, key=lambda p: str(p.relative_to(ROOT))):
            info = zipfile.ZipInfo(str(Path(ROOT.name) / path.relative_to(ROOT)), (2026, 11, 30, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, path.read_bytes())
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    archive.with_suffix(".zip.sha256").write_text(digest + "  " + archive.name + "\n")
    with zipfile.ZipFile(archive) as z:
        assert len(z.namelist()) == len(sources)
        for name, expected in hashes.items():
            assert hashlib.sha256(z.read(str(Path(ROOT.name) / name))).hexdigest() == expected
    print(json.dumps({"archive": str(archive.relative_to(ROOT)), "files": len(sources), "sha256": digest}, indent=2))


if __name__ == "__main__":
    main()
