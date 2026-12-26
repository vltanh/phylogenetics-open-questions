#!/usr/bin/env python3
"""Build and verify a deterministic, self-contained research source archive."""
from __future__ import annotations

import gzip
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tarfile


ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "submission"
GENERATED = {"submission/source.tar.gz", "submission/MANIFEST.json", "submission/SHA256SUMS"}
OMIT_DIRS = {".git", ".lake", "__pycache__", ".pytest_cache"}
OMIT_SUFFIXES = {".aux", ".log", ".out", ".toc", ".pyc", ".olean", ".ilean"}


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def source_files() -> list[Path]:
    paths = []
    for path in ROOT.rglob("*"):
        rel = path.relative_to(ROOT)
        if any(p in OMIT_DIRS for p in rel.parts):
            continue
        if path.is_symlink():
            raise ValueError(f"Source archive refuses symlinks: {rel}")
        if not path.is_file() or rel.as_posix() in GENERATED:
            continue
        if path.suffix in OMIT_SUFFIXES or rel.as_posix() == "checks/validation.json":
            continue
        paths.append(path)
    return sorted(paths, key=lambda p: p.relative_to(ROOT).as_posix())


def member_info(relative: str, data: bytes) -> tarfile.TarInfo:
    info = tarfile.TarInfo(f"{ROOT.name}/{relative}")
    info.size = len(data)
    info.mtime = 0
    info.mode = 0o644
    info.uid = info.gid = 0
    info.uname = info.gname = ""
    return info


def main() -> None:
    subprocess.run([sys.executable, str(ROOT / "checks/source_audit.py")],
                   cwd=ROOT, check=True)
    DEST.mkdir(exist_ok=True)
    entries = {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in source_files()}
    manifest = {
        "format": "sha256-source-manifest-v1",
        "question": "moulton2024.5",
        "status": "Partial",
        "formal_verification": "source-reviewed-uncompiled",
        "root": ROOT.name,
        "files": [{"path": name, "bytes": len(data), "sha256": digest(data)}
                  for name, data in entries.items()],
    }
    manifest_data = (json.dumps(manifest, indent=2, ensure_ascii=False) + "\n").encode()
    (DEST / "MANIFEST.json").write_bytes(manifest_data)
    entries["submission/MANIFEST.json"] = manifest_data
    archive = DEST / "source.tar.gz"
    with archive.open("wb") as raw:
        with gzip.GzipFile(fileobj=raw, mode="wb", filename="", mtime=0) as zipped:
            with tarfile.open(fileobj=zipped, mode="w", format=tarfile.USTAR_FORMAT) as tar:
                for name, data in sorted(entries.items()):
                    tar.addfile(member_info(name, data), io.BytesIO(data))

    # Verify complete membership and bytes, without extracting executable paths.
    with tarfile.open(archive, "r:gz") as tar:
        members = tar.getmembers()
        expected_names = [f"{ROOT.name}/{name}" for name in sorted(entries)]
        if [m.name for m in members] != expected_names:
            raise ValueError("Archive membership mismatch")
        for member, name in zip(members, sorted(entries)):
            stream = tar.extractfile(member)
            if stream is None or stream.read() != entries[name]:
                raise ValueError(f"Archive byte mismatch: {name}")
            if member.mtime != 0 or member.uid != 0 or member.gid != 0:
                raise ValueError(f"Nondeterministic archive metadata: {name}")
    for item in manifest["files"]:
        data = entries[item["path"]]
        if len(data) != item["bytes"] or digest(data) != item["sha256"]:
            raise ValueError(f"Manifest mismatch: {item['path']}")
    archive_hash = digest(archive.read_bytes())
    (DEST / "SHA256SUMS").write_text(
        f"{digest(manifest_data)}  MANIFEST.json\n{archive_hash}  source.tar.gz\n")
    print(json.dumps({"status": "archive verified", "source_files": len(manifest["files"]),
                      "archive_members": len(entries), "archive_bytes": archive.stat().st_size,
                      "archive_sha256": archive_hash}, indent=2))


if __name__ == "__main__":
    main()
