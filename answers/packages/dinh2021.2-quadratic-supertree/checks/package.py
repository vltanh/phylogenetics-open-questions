#!/usr/bin/env python3
"""Create the reproducible review/submission archive after source audits."""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
OMIT = {"submission.zip", "submission.sha256", "manifest.json"}
TEMP = {".aux", ".log", ".out", ".pyc"}


def main():
    files = sorted(p for p in ROOT.rglob("*") if p.is_file()
        and p.name not in OMIT and p.suffix not in TEMP
        and "__pycache__" not in p.parts and ".lake" not in p.parts)
    manifest = {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
    manifest_path = ROOT / "manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
    archive = ROOT / "submission.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in files + [manifest_path]:
            info = zipfile.ZipInfo(str(p.relative_to(ROOT)), date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, p.read_bytes())
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        for name, expected in manifest.items():
            assert hashlib.sha256(z.read(name)).hexdigest() == expected
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    (ROOT / "submission.sha256").write_text(digest + "  submission.zip\n")
    print(json.dumps({"files": len(manifest), "archive_bytes": archive.stat().st_size,
                      "sha256": digest, "status": "packaged; not submitted"}, indent=2))


if __name__ == "__main__":
    main()
