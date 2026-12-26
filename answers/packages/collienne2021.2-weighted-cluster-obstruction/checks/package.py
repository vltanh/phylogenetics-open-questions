#!/usr/bin/env python3
"""Create a deterministic source/PDF handoff; this does not run Lean or submit it."""
from hashlib import sha256
from pathlib import Path
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "submission"
IGNORED_DIRS = {"submission", ".lake", ".git", "__pycache__"}
IGNORED_SUFFIXES = {".aux", ".log", ".out", ".fls", ".fdb_latexmk", ".pyc"}


def main():
    OUT.mkdir(exist_ok=True)
    payload = {}
    for path in sorted(ROOT.rglob("*")):
        rel = path.relative_to(ROOT)
        if (not path.is_file() or any(p in IGNORED_DIRS for p in rel.parts)
                or path.suffix in IGNORED_SUFFIXES):
            continue
        if path.is_symlink():
            raise ValueError(f"Unexpected symlink: {rel}")
        payload[rel.as_posix()] = path.read_bytes()
    manifest = "".join(f"{sha256(data).hexdigest()}  {name}\n"
                       for name, data in payload.items()).encode()
    (OUT / "SHA256SUMS").write_bytes(manifest)
    payload["submission/SHA256SUMS"] = manifest
    archive = OUT / "palomar-package.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED,
                         compresslevel=9) as z:
        for name, data in sorted(payload.items()):
            info = zipfile.ZipInfo(f"{ROOT.name}/{name}", (2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    digest = sha256(archive.read_bytes()).hexdigest()
    (OUT / "palomar-package.zip.sha256").write_text(f"{digest}  {archive.name}\n")
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        assert len(z.namelist()) == len(payload)
        for name, data in payload.items():
            assert z.read(f"{ROOT.name}/{name}") == data
    print(json.dumps({"archive": str(archive.relative_to(ROOT)),
                      "files": len(payload), "bytes": archive.stat().st_size,
                      "sha256": digest}, indent=2))


if __name__ == "__main__":
    main()
