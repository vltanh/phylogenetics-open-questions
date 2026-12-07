#!/usr/bin/env python3
"""Build or check the deterministic source and PDF archive."""

import argparse
import hashlib
import io
import json
from pathlib import Path
import re
import zipfile

ROOT = Path(__file__).resolve().parents[1]
GENERATED = {"submission.zip", "submission.zip.sha256", "MANIFEST.json"}
SKIP_PARTS = {".git", ".lake", "__pycache__", "rendered", "tmp"}
SKIP_SUFFIXES = {".pyc", ".aux", ".log", ".out", ".fls", ".fdb_latexmk", ".synctex.gz"}


def collect_payload():
    return {
        path.relative_to(ROOT).as_posix(): path.read_bytes()
        for path in sorted(ROOT.rglob("*"))
        if path.is_file()
        and path.name not in GENERATED
        and not SKIP_PARTS.intersection(path.relative_to(ROOT).parts)
        and path.suffix not in SKIP_SUFFIXES
    }


def check_interfaces(payload):
    palomar = "lean/palomar/ConditionalLocarna/"
    config = json.loads(payload[palomar + "comparator.json"])
    interfaces = []
    for module in ("Challenge", "Solution"):
        source = payload[palomar + module + ".lean"].decode()
        if "\nnamespace ConditionalLocarnaChallenge\n" not in source:
            raise SystemExit(f"{module} must use the Comparator namespace.")
        interfaces.append(re.findall(r"(?ms)^theorem (\w+)(.*?) := by", source))
    if interfaces[0] != interfaces[1]:
        raise SystemExit("Challenge and Solution signatures differ.")
    if ["ConditionalLocarnaChallenge." + name for name, _ in interfaces[0]] != config["theorem_names"]:
        raise SystemExit("The theorem interfaces and Comparator configuration differ.")


def build_outputs(payload):
    manifest = {
        "format": 1,
        "verification": "Lean proofs of the finite score, quantile, profile, rank and graph statements",
        "files": [
            {"path": path, "bytes": len(body), "sha256": hashlib.sha256(body).hexdigest()}
            for path, body in sorted(payload.items())
        ],
    }
    manifest_bytes = (json.dumps(manifest, indent=2, ensure_ascii=False) + "\n").encode()
    bundle = io.BytesIO()
    with zipfile.ZipFile(bundle, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for path, body in sorted({**payload, "MANIFEST.json": manifest_bytes}.items()):
            info = zipfile.ZipInfo(path, (2026, 12, 3, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, body, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    archive_bytes = bundle.getvalue()
    digest = hashlib.sha256(archive_bytes).hexdigest()
    return {
        "MANIFEST.json": manifest_bytes,
        "submission.zip": archive_bytes,
        "submission.zip.sha256": f"{digest}  submission.zip\n".encode(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Compare outputs without writing any files.")
    options = parser.parse_args()
    payload = collect_payload()
    required = {
        "README.md", "SUBMISSION.md", "docs/RESEARCH.md", "docs/paper.tex", "docs/paper.pdf",
        "checks/verify.py", "checks/independent.py", "lean/Audit.lean", "lean/lakefile.toml",
        "lean/lake-manifest.json", "lean/lean-toolchain",
    }
    missing = required - payload.keys()
    if missing:
        raise SystemExit(f"Missing archive inputs: {', '.join(sorted(missing))}")
    check_interfaces(payload)
    for name, body in build_outputs(payload).items():
        path = ROOT / name
        if options.check:
            if not path.is_file() or path.read_bytes() != body:
                raise SystemExit(f"{name} differs from the generated file.")
        else:
            path.write_bytes(body)
    print((ROOT / "submission.zip.sha256").read_text(), end="")


if __name__ == "__main__":
    main()
