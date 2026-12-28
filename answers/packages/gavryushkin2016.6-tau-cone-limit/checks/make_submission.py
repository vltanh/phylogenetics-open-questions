#!/usr/bin/env python3
"""Create a deterministic, complete source/PDF submission archive."""
from pathlib import Path
import hashlib, zipfile
ROOT = Path(__file__).resolve().parents[1]
EXCLUDED = {"submission.zip", "submission.zip.sha256", "MANIFEST.sha256"}
def main():
    files = sorted(f for f in ROOT.rglob("*") if f.is_file()
                   and f.relative_to(ROOT).as_posix() not in EXCLUDED
                   and not any(x in {".lake", "__pycache__", ".git"} for x in f.parts))
    manifest = "".join(hashlib.sha256(f.read_bytes()).hexdigest() + "  " + f.relative_to(ROOT).as_posix() + "\n" for f in files)
    (ROOT / "MANIFEST.sha256").write_text(manifest)
    with zipfile.ZipFile(ROOT / "submission.zip", "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for f in files + [ROOT / "MANIFEST.sha256"]:
            entry = zipfile.ZipInfo(ROOT.name + "/" + f.relative_to(ROOT).as_posix(), (2026,11,29,0,0,0))
            entry.compress_type = zipfile.ZIP_DEFLATED
            entry.external_attr = 0o100644 << 16
            z.writestr(entry, f.read_bytes(), compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    digest = hashlib.sha256((ROOT / "submission.zip").read_bytes()).hexdigest()
    (ROOT / "submission.zip.sha256").write_text(digest + "  submission.zip\n")
    print(f"{len(files)} payload files; submission.zip SHA256 {digest}")
if __name__ == "__main__": main()
