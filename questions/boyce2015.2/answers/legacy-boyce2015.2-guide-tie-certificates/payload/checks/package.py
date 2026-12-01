#!/usr/bin/env python3
"""Build/check a deterministic Palomar handoff; never compiles or submits Lean.

Requires PyYAML and jsonschema for the vendored official metadata schema.
Archive paths are relative to the question root, with source_dir = lean.
"""
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import sys
import zipfile


ROOT = Path(__file__).resolve().parents[1]
OUTPUTS = {"submission.zip", "payload-manifest.json", "SHA256SUMS"}
EXCLUDED_DIRS = {"__pycache__", ".lake", ".git", ".tmp", "tmp", "temp"}
BUILD_SUFFIXES = (
    ".aux", ".log", ".out", ".toc", ".fls", ".fdb_latexmk", ".synctex.gz",
    ".pyc", ".pyo", ".tmp", ".temp", ".bak", ".swp", "~",
)
FIXED_TIMESTAMP = (2026, 11, 29, 0, 0, 0)


def source_files():
    """Select source artifacts, excluding recursive outputs and local build debris."""
    result = []
    for path in ROOT.rglob("*"):
        relative = path.relative_to(ROOT)
        if any(part in EXCLUDED_DIRS for part in relative.parts):
            continue
        if path.name in OUTPUTS or path.name.endswith(BUILD_SUFFIXES):
            continue
        if path.is_symlink():
            raise ValueError("Submission payload must contain ordinary files: " + str(relative))
        if path.is_file():
            result.append(path)
    return sorted(result, key=lambda p: p.relative_to(ROOT).as_posix())


def validate_sources():
    """Run static synchronization and metadata checks, not proof verification."""
    import yaml
    import jsonschema

    completed = subprocess.run(
        [sys.executable, str(ROOT / "lean/scripts/sync_palomar.py"), "--check"],
        cwd=ROOT, check=True, capture_output=True, text=True,
    )
    static = json.loads(completed.stdout)
    meta = yaml.safe_load((ROOT / "lean/palomar/GuideTies/formalization.yaml").read_text())
    schema = json.loads((ROOT / "checks/formalization-v0.4.schema.json").read_text())
    jsonschema.Draft7Validator(schema).validate(meta)
    config = json.loads((ROOT / "lean/palomar/GuideTies/comparator.json").read_text())
    targets = config["theorem_names"]
    mapped = []
    for statement in meta["alignment"]["statements"]:
        mapped.append(statement["lean"])
        mapped.extend(statement.get("supporting_declarations", []))
    if len(set(targets)) != len(targets) or len(set(mapped)) != len(mapped):
        raise ValueError("Duplicate comparator or paper-mapping target")
    if sorted(targets) != sorted(mapped) or len(targets) != static["targets"]:
        raise ValueError("Metadata, comparator and static source targets disagree")
    if static["compiled"] or static["implementation_admissions_or_custom_axioms"]:
        raise ValueError("Unexpected source-validation status")
    if meta["submission"]["source_dir"] != "lean":
        raise ValueError("Unexpected submission source_dir")
    for required in ("docs/paper.pdf", "docs/paper.tex", "docs/theorem-map.md",
                     "VERIFICATION.md", "SUBMISSION.md", "checks/verification.json",
                     "checks/profile-witness.json"):
        if not (ROOT / required).is_file():
            raise ValueError("Missing required artifact: " + required)
    return len(targets), len(meta["alignment"]["statements"])


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="validate the existing archive and hashes without writing")
    args = parser.parse_args()
    target_count, claim_count = validate_sources()
    payload = {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in source_files()}
    manifest = {
        "format": 1,
        "question": "boyce2015.2",
        "status": "Partial",
        "source_dir": "lean",
        "numbered_paper_claims": claim_count,
        "target_count": target_count,
        "lean_compiled": False,
        "sha256": {name: digest(data) for name, data in payload.items()},
    }
    manifest_bytes = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode()
    expected = dict(payload)
    expected["payload-manifest.json"] = manifest_bytes
    archive = ROOT / "submission.zip"
    manifest_path = ROOT / "payload-manifest.json"
    if args.check:
        if manifest_path.read_bytes() != manifest_bytes:
            raise ValueError("Payload manifest is stale")
        with zipfile.ZipFile(archive) as zf:
            if sorted(zf.namelist()) != sorted(expected):
                raise ValueError("Archive member set mismatch")
            for name, data in expected.items():
                if zf.read(name) != data:
                    raise ValueError("Stale archive member: " + name)
                info = zf.getinfo(name)
                if info.date_time != FIXED_TIMESTAMP:
                    raise ValueError("Nondeterministic archive timestamp: " + name)
    else:
        manifest_path.write_bytes(manifest_bytes)
        with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED,
                             compresslevel=9) as zf:
            for name, data in sorted(expected.items()):
                info = zipfile.ZipInfo(name, date_time=FIXED_TIMESTAMP)
                info.create_system = 3
                info.compress_type = zipfile.ZIP_DEFLATED
                info.external_attr = 0o100644 << 16
                zf.writestr(info, data, compresslevel=9)
    archive_digest = digest(archive.read_bytes())
    checksums = (archive_digest + "  submission.zip\n" +
                 digest(manifest_bytes) + "  payload-manifest.json\n")
    if args.check:
        if (ROOT / "SHA256SUMS").read_text() != checksums:
            raise ValueError("Archive or manifest checksum is stale")
    else:
        (ROOT / "SHA256SUMS").write_text(checksums)
    print(json.dumps({
        "metadata_schema": "official v0.4 snapshot",
        "numbered_paper_claims": claim_count,
        "targets": target_count,
        "source_dir": "lean",
        "payload_files": len(payload),
        "archive_members": len(expected),
        "sha256": archive_digest,
        "byte_check": args.check,
        "lean_compiled": False,
    }, indent=2))


if __name__ == "__main__":
    main()
