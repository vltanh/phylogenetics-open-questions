#!/usr/bin/env python3
"""Build a deterministic standalone submission archive; does not submit anything."""
from pathlib import Path
from hashlib import sha256
import json, zipfile

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "submission.zip"
EXCLUDED_SUFFIXES = {".aux", ".log", ".fls", ".fdb_latexmk", ".out", ".pyc"}


def files():
    for p in sorted(ROOT.rglob("*")):
        if not p.is_file() or any(s in p.parts for s in (".lake", "__pycache__")):
            continue
        if p.suffix in EXCLUDED_SUFFIXES or p.name in {"submission.zip", "submission.zip.sha256", "submission-manifest.json"}:
            continue
        yield p


def main():
    sources = list(files())
    manifest = {
        "question_id": "moutet2025.2", "title": "A sharp affine-cost region for earliest deletion reconstruction",
        "project_path": "lean", "status": "source-reviewed-uncompiled-draft",
        "mathematical_scope": "Sharp universal earliest-deletion threshold; general affine optimization remains open.",
        "compiled": False, "submitted": False,
        "files": [{"path": str(p.relative_to(ROOT)), "sha256": sha256(p.read_bytes()).hexdigest()} for p in sources],
    }
    mf = ROOT / "submission-manifest.json"
    mf.write_text(json.dumps(manifest, indent=2) + "\n")
    sources.append(mf)
    with zipfile.ZipFile(OUT, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for p in sorted(sources):
            info = zipfile.ZipInfo(str(p.relative_to(ROOT)), (2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o644 << 16
            archive.writestr(info, p.read_bytes())
    digest = sha256(OUT.read_bytes()).hexdigest()
    (ROOT / "submission.zip.sha256").write_text(f"{digest}  submission.zip\n")
    with zipfile.ZipFile(OUT) as archive:
        assert archive.testzip() is None
        assert len(archive.namelist()) == len(sources)
        for p in sources:
            assert archive.read(str(p.relative_to(ROOT))) == p.read_bytes()
    print(json.dumps({"archive": OUT.name, "sha256": digest, "files": len(sources)}, indent=2))


if __name__ == "__main__":
    main()
