#!/usr/bin/env python3
"""Build a deterministic standalone review archive after PDF review."""
import hashlib
import json
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parents[1]
EXCLUDE = {"submission.zip", "SHA256SUMS", "SOURCE_MANIFEST.json"}
SUFFIXES = {".aux", ".log", ".out", ".fdb_latexmk", ".fls", ".pyc"}


def digest(b):
    return hashlib.sha256(b).hexdigest()


def main():
    files = [p for p in sorted(ROOT.rglob("*")) if p.is_file()
             and p.name not in EXCLUDE and p.suffix not in SUFFIXES
             and "__pycache__" not in p.parts and ".lake" not in p.parts]
    assert (ROOT / "docs/paper.pdf").is_file(), "Build and review the PDF before packaging"
    manifest = {p.relative_to(ROOT).as_posix(): digest(p.read_bytes()) for p in files}
    m = ROOT / "SOURCE_MANIFEST.json"
    m.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    files.append(m)
    archive = ROOT / "submission.zip"
    with ZipFile(archive, "w", compression=ZIP_DEFLATED, compresslevel=9) as z:
        for p in sorted(files):
            name = ROOT.name + "/" + p.relative_to(ROOT).as_posix()
            info = ZipInfo(name, date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, p.read_bytes())
    with ZipFile(archive) as z:
        assert z.testzip() is None
        for p in files:
            assert z.read(ROOT.name + "/" + p.relative_to(ROOT).as_posix()) == p.read_bytes()
    (ROOT / "SHA256SUMS").write_text(
        digest(archive.read_bytes()) + "  submission.zip\n" +
        digest(m.read_bytes()) + "  SOURCE_MANIFEST.json\n")
    print(json.dumps({"source_files": len(manifest), "archive_bytes": archive.stat().st_size,
                      "sha256": digest(archive.read_bytes())}, indent=2))


if __name__ == "__main__":
    main()
