#!/usr/bin/env python3
"""Build and verify a deterministic submission ZIP from the current package."""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "submission"
OUT.mkdir(exist_ok=True)
ARCHIVE = OUT / "tkf91-convergence-palomar.zip"
MANIFEST = OUT / "MANIFEST.sha256"
SUMS = OUT / "SHA256SUMS"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def included(path):
    rel = path.relative_to(ROOT)
    return (path.is_file() and path not in (ARCHIVE, MANIFEST, SUMS)
            and not any(p in {".lake", "__pycache__", ".git"} for p in rel.parts)
            and path.suffix not in {".pyc", ".aux", ".log", ".out", ".toc"})


files = sorted(p for p in ROOT.rglob("*") if included(p))
entries = [(p.relative_to(ROOT).as_posix(), p.read_bytes()) for p in files]
MANIFEST.write_text("".join(f"{sha(data)}  {name}\n" for name, data in entries))
entries.append((MANIFEST.relative_to(ROOT).as_posix(), MANIFEST.read_bytes()))
with zipfile.ZipFile(ARCHIVE, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as out:
    for name, data in sorted(entries):
        info = zipfile.ZipInfo(f"{ROOT.name}/{name}", (2026, 11, 29, 0, 0, 0))
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = 0o100644 << 16
        out.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
with zipfile.ZipFile(ARCHIVE) as check:
    assert check.testzip() is None
    assert len(check.namelist()) == len(entries)
    for name, data in entries:
        assert check.read(f"{ROOT.name}/{name}") == data
archive_hash = sha(ARCHIVE.read_bytes())
SUMS.write_text(f"{archive_hash}  {ARCHIVE.name}\n")
print(json.dumps({"archive": str(ARCHIVE.relative_to(ROOT)), "files": len(entries),
                  "bytes": ARCHIVE.stat().st_size, "sha256": archive_hash,
                  "payload_verified": True}, indent=2))
