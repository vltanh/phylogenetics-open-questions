#!/usr/bin/env python3
"""Create a deterministic complete question source archive after static audit."""
from hashlib import sha256
from pathlib import Path
import json
import zipfile
import audit

ROOT = Path(__file__).resolve().parents[2]


def main():
    audit.main()
    out = ROOT / "submission"
    out.mkdir(exist_ok=True)
    files = [p for p in ROOT.rglob("*") if p.is_file()
             and not any(x in p.relative_to(ROOT).parts for x in ("submission", ".lake", "__pycache__"))
             and p.suffix not in (".aux", ".log", ".out", ".toc", ".pyc", ".fls", ".fdb_latexmk")]
    files.sort(key=lambda p: p.relative_to(ROOT).as_posix())
    manifest = {p.relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest() for p in files}
    archive = out / "multispam-branch-lengths-palomar.zip"
    with zipfile.ZipFile(archive, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in files:
            info = zipfile.ZipInfo(ROOT.name + "/" + p.relative_to(ROOT).as_posix(), (2026, 11, 29, 0, 0, 0))
            info.compress_type, info.external_attr = zipfile.ZIP_DEFLATED, 0o100644 << 16
            z.writestr(info, p.read_bytes())
    with zipfile.ZipFile(archive) as z:
        for p in files:
            assert z.read(ROOT.name + "/" + p.relative_to(ROOT).as_posix()) == p.read_bytes()
    (out / "SOURCE_MANIFEST.json").write_text(json.dumps(manifest, indent=2) + "\n")
    digest = sha256(archive.read_bytes()).hexdigest()
    (out / "SHA256SUMS").write_text(f"{digest}  {archive.name}\n")
    print(json.dumps(dict(files=len(files), sha256=digest, archive=str(archive), byte_comparison="PASS"), indent=2))


if __name__ == "__main__":
    main()
