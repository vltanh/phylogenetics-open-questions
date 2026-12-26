#!/usr/bin/env python3
"""Build a deterministic source/PDF submission archive; does not upload it."""
from pathlib import Path
import gzip
import hashlib
import io
import json
import tarfile

ROOT = Path(__file__).resolve().parent.parent
SUB = ROOT / "submission"
ARCHIVE = SUB / "brownian-certificates-palomar.tar.gz"
EXCLUDED = {ARCHIVE.name, "bundle.sha256", "package-manifest.json"}
AUXILIARY = {".aux", ".log", ".out", ".fls", ".fdb_latexmk", ".synctex.gz", ".pyc"}


def accepted(p):
    rel = p.relative_to(ROOT)
    return (p.is_file() and p.name not in EXCLUDED
            and not any(x in {".lake", "__pycache__", ".git"} for x in rel.parts)
            and p.suffix not in AUXILIARY)


def main():
    files = sorted((p for p in ROOT.rglob("*") if accepted(p)), key=lambda p: p.as_posix())
    manifest = {"status": "Partial; uncompiled Lean draft", "files": [
        {"path": p.relative_to(ROOT).as_posix(), "bytes": p.stat().st_size,
         "sha256": hashlib.sha256(p.read_bytes()).hexdigest()} for p in files]}
    manifest_path = SUB / "package-manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
    files.append(manifest_path)
    with ARCHIVE.open("wb") as output:
        with gzip.GzipFile(filename="", mode="wb", fileobj=output, mtime=0) as gz:
            with tarfile.open(fileobj=gz, mode="w") as tar:
                for p in sorted(files, key=lambda p:p.as_posix()):
                    data = p.read_bytes()
                    item = tarfile.TarInfo(ROOT.name + "/" + p.relative_to(ROOT).as_posix())
                    item.size = len(data)
                    item.mtime = 0
                    item.mode = 0o644
                    item.uid = item.gid = 0
                    item.uname = item.gname = ""
                    tar.addfile(item, io.BytesIO(data))
    digest = hashlib.sha256(ARCHIVE.read_bytes()).hexdigest()
    (SUB / "bundle.sha256").write_text(digest + "  " + ARCHIVE.name + "\n")
    with tarfile.open(ARCHIVE) as tar:
        assert len(tar.getmembers()) == len(files)
        for entry in manifest["files"]:
            payload = tar.extractfile(ROOT.name + "/" + entry["path"]).read()
            assert hashlib.sha256(payload).hexdigest() == entry["sha256"]
    print(json.dumps({"archive":ARCHIVE.name, "members":len(files), "sha256":digest},indent=2))


if __name__ == "__main__":
    main()
