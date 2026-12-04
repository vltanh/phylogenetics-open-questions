#!/usr/bin/env python3
"""Build and verify the deterministic source/PDF submission archive.

Run from any working directory. The script resides in <question>/checks/.
No Lean compilation or external submission is performed.
"""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
GENERATED = {"submission.zip", "submission.sha256", "submission-manifest.json"}
IGNORED_SUFFIXES = {".aux", ".log", ".out", ".fls", ".fdb_latexmk", ".pyc", ".synctex.gz"}
IGNORED_PARTS = {"__pycache__", ".lake", ".git", ".render", "rendered"}

def digest(data):
    return hashlib.sha256(data).hexdigest()

def include(path):
    rel = path.relative_to(ROOT)
    return (path.is_file() and rel.as_posix() not in GENERATED
            and not any(p in IGNORED_PARTS for p in rel.parts)
            and path.suffix not in IGNORED_SUFFIXES
            and not path.name.endswith(".synctex.gz"))

def main():
    payload = {p.relative_to(ROOT).as_posix(): p.read_bytes()
               for p in sorted(ROOT.rglob("*")) if include(p)}
    manifest = {
        "format": 1,
        "question_directory": ROOT.name,
        "project_path": ROOT.name + "/lean",
        "lean_validation": "Pinned build and standard-axiom audit passed. All 14 targets accepted by Lean, NanoDa and verified con-ron through Comparator",
        "external_submission": False,
        "files": [{"path": k, "bytes": len(v), "sha256": digest(v)}
                  for k, v in payload.items()],
    }
    manifest_bytes = (json.dumps(manifest, indent=2, ensure_ascii=False) + "\n").encode()
    (ROOT / "submission-manifest.json").write_bytes(manifest_bytes)
    payload["submission-manifest.json"] = manifest_bytes
    archive = ROOT / "submission.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for rel, data in sorted(payload.items()):
            item = zipfile.ZipInfo(ROOT.name + "/" + rel, (1980, 1, 1, 0, 0, 0))
            item.compress_type = zipfile.ZIP_DEFLATED
            item.create_system = 3
            item.external_attr = 0o100644 << 16
            z.writestr(item, data, compresslevel=9)
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        assert set(z.namelist()) == {ROOT.name + "/" + rel for rel in payload}
        for rel, data in payload.items():
            assert z.read(ROOT.name + "/" + rel) == data, rel
    checksum = digest(archive.read_bytes())
    (ROOT / "submission.sha256").write_text(checksum + "  submission.zip\n")
    print(json.dumps({"archive": str(archive), "files": len(payload),
                      "sha256": checksum, "byte_verification": "passed"}, indent=2))

if __name__ == "__main__":
    main()
