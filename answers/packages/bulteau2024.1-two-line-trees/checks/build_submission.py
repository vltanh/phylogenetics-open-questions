#!/usr/bin/env python3
"""Build a deterministic Palomar handoff archive without external submission."""
import hashlib
import json
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
excluded = {"submission.zip", "submission.zip.sha256", "MANIFEST.sha256"}


def included():
    return [p for p in sorted(ROOT.rglob("*")) if p.is_file()
            and p.name not in excluded and "__pycache__" not in p.parts
            and not any(part in {".lake", ".git"} for part in p.relative_to(ROOT).parts)]


def main():
    files = included()
    manifest = "".join(hashlib.sha256(p.read_bytes()).hexdigest() + "  " +
                       str(p.relative_to(ROOT)) + "\n" for p in files)
    (ROOT / "MANIFEST.sha256").write_text(manifest)
    files.append(ROOT / "MANIFEST.sha256")
    destination = ROOT / "submission.zip"
    with zipfile.ZipFile(destination, "w", compression=zipfile.ZIP_DEFLATED) as z:
        for p in sorted(files):
            info = zipfile.ZipInfo(str(p.relative_to(ROOT)), date_time=(1980, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, p.read_bytes())
    digest = hashlib.sha256(destination.read_bytes()).hexdigest()
    (ROOT / "submission.zip.sha256").write_text(digest + "  submission.zip\n")
    with zipfile.ZipFile(destination) as z:
        for p in files:
            assert z.read(str(p.relative_to(ROOT))) == p.read_bytes()
    print(json.dumps({"files": len(files), "sha256": digest, "status": "prepared, not submitted"}))


if __name__ == "__main__":
    main()
