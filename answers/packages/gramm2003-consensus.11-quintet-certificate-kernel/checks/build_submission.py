#!/usr/bin/env python3
"""Build or verify the deterministic, self-contained question submission ZIP.

Only Python's standard library is used. This packages existing artifacts; it
does not execute mathematical checks, Lean, Comparator, or a submission service.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import stat
import tempfile
import zipfile
import zlib


ROOT = Path(__file__).resolve().parent.parent
STAMP = (1980, 1, 1, 0, 0, 0)
MODE = (stat.S_IFREG | 0o644) << 16
ROOT_INPUTS = {"README.md", "RESEARCH.md", "SUBMISSION.md", "LICENSE", "LICENSE.md", "LICENSE.txt"}
LEAN_CONFIG = {"lean-toolchain", "lake-manifest.json", "lakefile.toml", "lakefile.lean"}
SUFFIXES = {
    "docs": {".md", ".tex", ".bib", ".pdf"},
    "checks": {".mjs", ".js", ".py", ".json", ".md", ".csv", ".tsv", ".txt", ".yaml", ".yml"},
    "lean": {".lean", ".py", ".sh", ".json", ".yaml", ".yml", ".md", ".toml"},
}
EXCLUDED_DIRS = {"__pycache__", "node_modules", "build", "dist", "venv"}


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def selected(relative: Path) -> bool:
    """An allowlist excludes auxiliary files, caches, and existing archives."""
    parts = relative.parts
    if any(p.startswith(".") or p in EXCLUDED_DIRS for p in parts):
        return False
    if len(parts) == 1:
        return relative.name in ROOT_INPUTS
    section = parts[0]
    if section == "lean" and len(parts) == 2 and relative.name in LEAN_CONFIG:
        return True
    return section in SUFFIXES and relative.suffix.lower() in SUFFIXES[section]


def source_payload() -> dict[str, bytes]:
    payload: dict[str, bytes] = {}
    for path in sorted(ROOT.rglob("*")):
        relative = path.relative_to(ROOT)
        if not selected(relative):
            continue
        if path.is_symlink():
            raise ValueError(f"Selected input must not be a symbolic link: {relative}")
        if not path.is_file():
            continue
        name = relative.as_posix()
        if "\n" in name or "\r" in name or "\\" in name:
            raise ValueError(f"Unsafe manifest path: {name!r}")
        payload[name] = path.read_bytes()
    required = {
        "README.md", "RESEARCH.md", "SUBMISSION.md", "docs/paper.tex", "docs/paper.pdf",
        "lean/lean-toolchain", "lean/lake-manifest.json", "checks/build_submission.py",
        "checks/kernel.mjs", "checks/check.mjs", "checks/reduce.mjs", "checks/check_reduction.mjs",
    }
    missing = required - payload.keys()
    if missing:
        raise ValueError(f"Missing required submission inputs: {sorted(missing)}")
    if not ({"lean/lakefile.toml", "lean/lakefile.lean"} & payload.keys()):
        raise ValueError("The archive needs a Lean project file under lean/")
    if not any(n.startswith("lean/palomar/") and n.endswith("/formalization.yaml")
               for n in payload):
        raise ValueError("The archive needs Palomar formalization metadata")
    return dict(sorted(payload.items()))


def manifest(payload: dict[str, bytes]) -> bytes:
    # SHA256SUMS cannot hash itself; the ZIP's external checksum covers it.
    return "".join(f"{sha256(data)}  {name}\n" for name, data in payload.items()).encode("utf-8")


def archive(payload: dict[str, bytes], sums: bytes) -> bytes:
    members = dict(payload)
    members["SHA256SUMS"] = sums
    stream = io.BytesIO()
    # Stored entries avoid any dependency on zlib compression-version output.
    with zipfile.ZipFile(stream, "w", compression=zipfile.ZIP_STORED) as target:
        for relative, data in sorted(members.items()):
            info = zipfile.ZipInfo(f"{ROOT.name}/{relative}", date_time=STAMP)
            info.create_system = 3
            info.create_version = 20
            info.extract_version = 20
            info.external_attr = MODE
            info.internal_attr = 0
            info.compress_type = zipfile.ZIP_STORED
            info.extra = b""
            info.comment = b""
            target.writestr(info, data)
    return stream.getvalue()


def verify_archive(data: bytes, payload: dict[str, bytes], sums: bytes) -> None:
    expected = {f"{ROOT.name}/{name}": value for name, value in payload.items()}
    expected[f"{ROOT.name}/SHA256SUMS"] = sums
    hashes = {}
    for line in sums.decode("utf-8").splitlines():
        digest, name = line.split("  ", 1)
        if name in hashes:
            raise ValueError(f"Duplicate manifest entry: {name}")
        hashes[name] = digest
    if hashes != {name: sha256(value) for name, value in payload.items()}:
        raise ValueError("Payload SHA256SUMS does not match the source snapshot")
    with zipfile.ZipFile(io.BytesIO(data), "r") as source:
        infos = source.infolist()
        if [i.filename for i in infos] != sorted(expected):
            raise ValueError("Unexpected, duplicated, missing, or unordered ZIP entries")
        if source.comment != b"" or source.testzip() is not None:
            raise ValueError("ZIP comment or CRC validation failed")
        for info in infos:
            value = source.read(info)
            original = expected[info.filename]
            if value != original or sha256(value) != sha256(original):
                raise ValueError(f"Archived bytes/hash differ: {info.filename}")
            if info.CRC != zlib.crc32(value) & 0xFFFFFFFF:
                raise ValueError(f"Archived CRC differs: {info.filename}")
            if (info.date_time != STAMP or info.create_system != 3
                    or info.external_attr != MODE or info.internal_attr != 0
                    or info.compress_type != zipfile.ZIP_STORED
                    or info.extra != b"" or info.comment != b""):
                raise ValueError(f"Nondeterministic entry metadata: {info.filename}")


def write_atomic(path: Path, value: bytes) -> None:
    with tempfile.NamedTemporaryFile(prefix=".submission-", dir=ROOT, delete=False) as handle:
        temporary = Path(handle.name)
        try:
            handle.write(value)
            handle.flush()
            os.fsync(handle.fileno())
        except BaseException:
            temporary.unlink(missing_ok=True)
            raise
    try:
        temporary.chmod(0o644)
        temporary.replace(path)
    finally:
        temporary.unlink(missing_ok=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify existing artifacts without writing")
    args = parser.parse_args()
    payload = source_payload()
    sums = manifest(payload)
    data = archive(payload, sums)
    if archive(payload, sums) != data:
        raise ValueError("Repeated in-memory archive builds differ")
    verify_archive(data, payload, sums)
    checksum = f"{sha256(data)}  submission.zip\n".encode("ascii")
    outputs = {"SHA256SUMS": sums, "submission.zip": data, "submission.zip.sha256": checksum}
    if source_payload() != payload:
        raise ValueError("Source artifacts changed during packaging; rebuild from a stable snapshot")
    for name, value in outputs.items():
        path = ROOT / name
        if args.check:
            if not path.is_file() or path.read_bytes() != value:
                raise ValueError(f"Missing or stale archive artifact: {name}")
        else:
            write_atomic(path, value)
    # Check the actual delivered bytes, not only the pre-write in-memory ZIP.
    verify_archive((ROOT / "submission.zip").read_bytes(), payload, sums)
    if (ROOT / "submission.zip.sha256").read_bytes() != checksum:
        raise ValueError("External ZIP checksum differs")
    print(json.dumps({
        "package": ROOT.name,
        "mode": "checked" if args.check else "built",
        "payload_files": len(payload),
        "archive_entries": len(payload) + 1,
        "archive_bytes": len(data),
        "archive_sha256": sha256(data),
        "payload_manifest_sha256": sha256(sums),
        "verification": "exact source parity, every payload SHA-256, every CRC, fixed metadata",
    }, sort_keys=True))


if __name__ == "__main__":
    main()
