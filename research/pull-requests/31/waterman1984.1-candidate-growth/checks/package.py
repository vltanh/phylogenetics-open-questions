#!/usr/bin/env python3
"""Create a deterministic standalone Palomar source package; never invokes Lean."""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]


def main():
    files = sorted(p for p in ROOT.rglob("*") if p.is_file() and
                   not any(part in {".lake", "__pycache__"} for part in p.parts) and
                   p.suffix not in {".aux", ".log", ".out", ".toc", ".fls", ".fdb_latexmk", ".pyc"} and
                   p.name not in {"submission.zip", "SUBMISSION.json"})
    archive = ROOT / "submission.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for path in files:
            info = zipfile.ZipInfo(str(path.relative_to(ROOT)), date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, path.read_bytes())
    with zipfile.ZipFile(archive) as z:
        assert len(z.namelist()) == len(files)
        for path in files:
            assert z.read(str(path.relative_to(ROOT))) == path.read_bytes()
    manifest = {"question_id": "waterman1984.1", "archive": "submission.zip",
                "archive_sha256": hashlib.sha256(archive.read_bytes()).hexdigest(),
                "project_path": "lean", "comparator": "palomar/WatermanCandidates/comparator.json",
                "formalization": "palomar/WatermanCandidates/formalization.yaml",
                "lean_version": "v4.37.0-rc1", "validation_status": "reviewed-draft-not-compiled",
                "submitted": False, "archive_entries": len(files)}
    (ROOT / "SUBMISSION.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps(manifest, indent=2))


if __name__ == "__main__":
    main()
