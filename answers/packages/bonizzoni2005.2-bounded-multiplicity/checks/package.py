#!/usr/bin/env python3
"""Build and byte-check a deterministic, self-contained submission archive."""
from pathlib import Path
import hashlib
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDE_SUFFIXES = {".aux", ".log", ".out", ".fls", ".fdb_latexmk", ".pyc", ".olean", ".ilean"}


def main():
    dest = ROOT / "submission"
    dest.mkdir(exist_ok=True)
    files = []
    for p in sorted(ROOT.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(ROOT)
        if any(x in {".lake", "__pycache__", "tmp"} for x in rel.parts):
            continue
        if p.suffix in EXCLUDE_SUFFIXES:
            continue
        if rel.as_posix() in {"submission/submission.zip", "submission/submission.sha256", "submission/source.sha256"}:
            continue
        files.append((rel.as_posix(), p.read_bytes()))
    assert "docs/paper.pdf" in dict(files)
    manifest = "".join(f"{hashlib.sha256(data).hexdigest()}  {name}\n" for name, data in files).encode()
    archive = dest / "submission.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for name, data in files + [("MANIFEST.sha256", manifest)]:
            info = zipfile.ZipInfo(name, (2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, data)
    with zipfile.ZipFile(archive) as z:
        assert set(z.namelist()) == {name for name, _ in files} | {"MANIFEST.sha256"}
        for name, data in files:
            assert z.read(name) == data
        assert z.read("MANIFEST.sha256") == manifest
        assert z.testzip() is None
    (dest / "source.sha256").write_bytes(manifest)
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    (dest / "submission.sha256").write_text(f"{digest}  submission.zip\n")
    print(f"{len(files) + 1} archive entries, exact bytes verified; SHA-256 {digest}")


if __name__ == "__main__":
    main()
