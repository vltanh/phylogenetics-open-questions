#!/usr/bin/env python3
"""Build the standalone ZIP and check its tracked sources and checksums."""

import argparse
import hashlib
import io
import json
from pathlib import Path
import subprocess
import zipfile


ROOT = Path(__file__).resolve().parents[1]
SUBMISSION = ROOT / "submission"
ARCHIVE = SUBMISSION / "source.zip"
MANIFEST = SUBMISSION / "manifest.json"
CHECKSUMS = SUBMISSION / "SHA256SUMS"
EXCLUDED = {".lake", "__pycache__"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def collect():
    paths = [ROOT / name for name in (".gitignore", "LICENSE", "README.md")]
    for directory in ("checks", "docs", "lean"):
        for path in (ROOT / directory).rglob("*"):
            if path.is_file() and EXCLUDED.isdisjoint(path.relative_to(ROOT).parts):
                paths.append(path)
    return {
        path.relative_to(ROOT).as_posix(): path.read_bytes()
        for path in sorted(paths)
    }


def build_archive(inputs):
    stream = io.BytesIO()
    with zipfile.ZipFile(stream, mode="w") as archive:
        for path, contents in inputs.items():
            entry = zipfile.ZipInfo(path)
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, contents, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    return stream.getvalue()


def expected_manifest(inputs, archive, source, tree):
    return {
        "question_id": "starbeast.4",
        "source_commit": source,
        "source_tree": tree,
        "source_repository_url": "https://github.com/vltanh/phylogenetics-open-questions",
        "archive": {"path": ARCHIVE.name, "bytes": len(archive), "sha256": digest(archive)},
        "project_path": "lean",
        "metadata_path": "lean/formalization.yaml",
        "comparator_path": "lean/palomar/CollapsePrior/comparator.json",
        "paper_path": "docs/paper.pdf",
        "lean_toolchain": inputs["lean/lean-toolchain"].decode().strip(),
        "mathlib_revision": next(
            entry["rev"]
            for entry in json.loads(inputs["lean/lake-manifest.json"])["packages"]
            if entry["name"] == "mathlib"
        ),
        "files": {path: digest(contents) for path, contents in inputs.items()},
    }


def provenance_at(source):
    repository = subprocess.check_output(["git", "rev-parse", "--show-toplevel"], cwd=ROOT, text=True).strip()
    package = ROOT.relative_to(repository).as_posix()
    tree = subprocess.check_output(["git", "rev-parse", f"{source}:{package}"], cwd=ROOT, text=True).strip()
    return package, tree


def main():
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--source-commit")
    options = parser.parse_args()

    inputs = collect()
    archive = build_archive(inputs)
    source = options.source_commit or json.loads(MANIFEST.read_bytes())["source_commit"]
    package, tree = provenance_at(source)
    for path, contents in inputs.items():
        tracked = subprocess.check_output(["git", "show", f"{source}:{package}/{path}"], cwd=ROOT)
        assert tracked == contents, f"{path} differs from the pinned source revision"
    manifest = expected_manifest(inputs, archive, source, tree)
    manifest_bytes = (json.dumps(manifest, indent=2) + "\n").encode()
    checksum = f"{digest(manifest_bytes)}  {MANIFEST.name}\n{digest(archive)}  {ARCHIVE.name}\n"

    if options.check:
        assert ARCHIVE.read_bytes() == archive, "Archive differs from reproduced ZIP"
        assert MANIFEST.read_bytes() == manifest_bytes, "Manifest differs from package sources"
        assert CHECKSUMS.read_text() == checksum, "Package checksums differ"
    else:
        ARCHIVE.write_bytes(archive)
        MANIFEST.write_bytes(manifest_bytes)
        CHECKSUMS.write_text(checksum)
    print("The standalone archive matches the pinned source.")


if __name__ == "__main__":
    main()
