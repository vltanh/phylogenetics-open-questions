#!/usr/bin/env python3
"""Build or check a deterministic source/PDF submission bundle, without Lean."""
from pathlib import Path
from hashlib import sha256
from io import BytesIO
import argparse
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "palomar-submission.zip"
MANIFEST = ROOT / "submission-manifest.json"


def source_paths():
    allowed = {".md", ".tex", ".pdf", ".py", ".lean", ".toml", ".json", ".yaml"}
    return sorted(p for p in ROOT.rglob("*") if p.is_file()
                  and p not in (ARCHIVE, MANIFEST)
                  and not any(part in (".lake", "__pycache__", ".git") for part in p.parts)
                  and (p.suffix in allowed or p.name in ("lean-toolchain", ".gitignore")))


def contents():
    files = {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in source_paths()}
    required = ["docs/paper.pdf", "docs/paper.tex", "README.md", "RESEARCH.md", "VERIFICATION.md",
                "lean/lakefile.toml", "lean/lake-manifest.json", "lean/lean-toolchain",
                "lean/palomar/GTRScore/Challenge.lean", "lean/palomar/GTRScore/Solution.lean",
                "lean/palomar/GTRScore/comparator.json", "lean/palomar/GTRScore/formalization.yaml"]
    assert all(name in files for name in required), "Missing submission member"
    manifest = {
        "question": "spade2020.3", "catalogue_status": "Partial",
        "scoped_result_status": "Claimed", "lean_status": "lean-verified",
        "lean_scope": "Column, score, profile comparison and drift certificates",
        "project_root_inside_archive": ROOT.name + "/lean",
        "sha256": {name: sha256(data).hexdigest() for name, data in files.items()},
    }
    manifest_bytes = (json.dumps(manifest, indent=2) + "\n").encode()
    files[MANIFEST.name] = manifest_bytes
    buffer = BytesIO()
    with zipfile.ZipFile(buffer, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for name, data in sorted(files.items()):
            info = zipfile.ZipInfo(ROOT.name + "/" + name, (2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, data)
    return manifest_bytes, buffer.getvalue(), len(files)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    manifest, archive, count = contents()
    if args.check:
        assert MANIFEST.read_bytes() == manifest, "Source hashes changed; rebuild bundle"
        assert ARCHIVE.read_bytes() == archive, "Archive does not match deterministic build"
    else:
        MANIFEST.write_bytes(manifest)
        ARCHIVE.write_bytes(archive)
    print(f"PASS: {count} deterministic archive members; SHA256 {sha256(archive).hexdigest()}; no Lean/Palomar execution")
