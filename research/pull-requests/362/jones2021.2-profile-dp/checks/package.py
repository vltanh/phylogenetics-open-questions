#!/usr/bin/env python3
"""Check source interfaces and prepare a deterministic, self-contained archive.

This script never runs Lean, Lake, Comparator or NanoDa. Source checks are not
an elaboration, kernel, semantic, or publication-priority certificate.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import zipfile

ROOT = Path(__file__).resolve().parents[1]
PALOMAR = ROOT / "lean/palomar/ProfileDP"
EXCLUDED_PARTS = {".git", ".lake", "__pycache__", "rendered", "tmp"}
EXCLUDED_FILES = {"submission.zip", "submission.zip.sha256", "MANIFEST.sha256", "TARGETS.lean"}
EXCLUDED_SUFFIXES = {".pyc", ".aux", ".log", ".out", ".toc", ".fls", ".fdb_latexmk"}


def clean_lean(text):
    """Remove nested comments while preserving line boundaries and strings."""
    output, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if text[i] == "\n":
                output.append("\n")
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        elif text[i] == '"':
            start = i
            i += 1
            while i < len(text):
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            output.append(text[start:i])
        else:
            output.append(text[i])
            i += 1
    if depth:
        raise ValueError("Unclosed Lean block comment")
    return "".join(output)


def theorem_headers(path):
    text = clean_lean(path.read_text())
    result = {}
    for match in re.finditer(r"(?m)^\s*(?:private\s+)?theorem\s+([^\s({:]+)", text):
        i, depth = match.end(), 0
        while i < len(text):
            ch = text[i]
            if ch in "({[":
                depth += 1
            elif ch in ")}]":
                depth -= 1
            elif text.startswith(":=", i) and depth == 0:
                break
            i += 1
        if i == len(text):
            raise ValueError(f"Missing theorem body: {path.name}:{match.group(1)}")
        name = match.group(1)
        if name in result:
            raise ValueError(f"Duplicate target name: {name}")
        result[name] = re.sub(r"\s+", " ", text[match.end():i]).strip()
    return result


def shared_definitions():
    challenge = (PALOMAR / "Challenge.lean").read_text()
    begin, end = "-- BEGIN SHARED DEFINITIONS\n", "-- END SHARED DEFINITIONS"
    if challenge.count(begin) != 1 or challenge.count(end) != 1:
        raise ValueError("Expected one shared-definition block in the Challenge")
    copied = challenge.split(begin, 1)[1].split(end, 1)[0].strip()
    definition_file = (ROOT / "lean/ProfileDP/Defs.lean").read_text()
    canonical = definition_file[definition_file.index("namespace ProfileDP"):].strip()
    if copied != canonical:
        raise ValueError("Challenge definitions differ from the canonical Defs module")


def audit():
    import jsonschema
    import yaml

    errors, inventory = [], []
    for path in sorted((ROOT / "lean").rglob("*.lean")):
        if ".lake" in path.parts or path.name == "TARGETS.lean":
            continue
        source = path.read_text()
        clean = clean_lean(source)
        if path.name != "Challenge.lean":
            if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", clean):
                errors.append(f"Admission or unsupported trust extension: {path.relative_to(ROOT)}")
        else:
            for imports in re.findall(r"(?m)^\s*(?:public\s+)?import\s+(.+)$", clean):
                if any(not name.startswith(("Mathlib", "Init", "Lean", "Std")) for name in imports.split()):
                    errors.append("Challenge imports project proofs")
        inventory.append({"path": str(path.relative_to(ROOT)), "lines": len(source.splitlines())})
    try:
        shared_definitions()
    except Exception as exc:
        errors.append(str(exc))
    config = json.loads((PALOMAR / "comparator.json").read_text())
    challenge = theorem_headers(PALOMAR / "Challenge.lean")
    solution = theorem_headers(PALOMAR / "Solution.lean")
    target_names = [name.rsplit(".", 1)[-1] for name in config["theorem_names"]]
    if len(target_names) != len(set(target_names)):
        errors.append("Duplicate Comparator target")
    if set(target_names) != set(challenge) or set(challenge) != set(solution):
        errors.append("Challenge/Solution/Comparator inventories differ")
    for name in target_names:
        if challenge.get(name) != solution.get(name):
            errors.append(f"Target signature differs: {name}")
    if set(config.get("permitted_axioms", [])) != {"propext", "Quot.sound", "Classical.choice"}:
        errors.append("Unexpected Comparator axiom allowance")
    if config.get("enable_nanoda") is not True:
        errors.append("NanoDa is not enabled in the handoff configuration")
    schema = json.loads((ROOT / "checks/formalization.schema.json").read_text())
    metadata = yaml.safe_load((PALOMAR / "formalization.yaml").read_text())
    try:
        jsonschema.validate(metadata, schema)
    except jsonschema.ValidationError as exc:
        errors.append(f"Official v0.4 metadata schema: {exc.message}")
    aligned = {entry["lean"] for entry in metadata["alignment"]["statements"]}
    if aligned != set(config["theorem_names"]):
        errors.append("Metadata alignment differs from Comparator targets")
    manifest = json.loads((ROOT / "lean/lake-manifest.json").read_text())
    for dep in manifest["packages"]:
        if dep["type"] == "git" and not re.fullmatch(r"[a-f0-9]{40}", dep["rev"]):
            errors.append(f"Unpinned dependency: {dep['name']}")
    if not (ROOT / "docs/paper.pdf").is_file():
        errors.append("Missing rendered manuscript")
    result = {"status": "passed" if not errors else "failed",
              "scope": "static source and package checks only",
              "lean_compiled": False, "kernel_checked": False,
              "comparator_executed": False, "nanoda_executed": False,
              "target_count": len(target_names), "targets": config["theorem_names"],
              "source_inventory": inventory, "errors": errors}
    (ROOT / "checks/static-audit.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: result[k] for k in ("status", "target_count", "errors")}, indent=2))
    if errors:
        raise SystemExit(1)


def source_files():
    for path in sorted(ROOT.rglob("*")):
        rel = path.relative_to(ROOT)
        if not path.is_file() or any(part in EXCLUDED_PARTS for part in rel.parts):
            continue
        if path.name in EXCLUDED_FILES or path.suffix in EXCLUDED_SUFFIXES or path.name.endswith(".synctex.gz"):
            continue
        if path.is_symlink():
            raise ValueError(f"Symlink cannot be archived: {rel}")
        yield str(Path(ROOT.name) / rel), path


def archive():
    files = list(source_files())
    with zipfile.ZipFile(ROOT / "submission.zip", "w", zipfile.ZIP_DEFLATED, compresslevel=9) as target:
        for name, path in files:
            entry = zipfile.ZipInfo(name, (2026, 11, 29, 0, 0, 0))
            entry.external_attr = 0o100644 << 16
            entry.compress_type = zipfile.ZIP_DEFLATED
            target.writestr(entry, path.read_bytes())
    manifest = "".join(f"{hashlib.sha256(path.read_bytes()).hexdigest()}  {name}\n" for name, path in files)
    (ROOT / "MANIFEST.sha256").write_text(manifest)
    digest = hashlib.sha256((ROOT / "submission.zip").read_bytes()).hexdigest()
    (ROOT / "submission.zip.sha256").write_text(f"{digest}  submission.zip\n")
    verify_archive()


def verify_archive():
    files = dict(source_files())
    manifest = dict(line.split("  ", 1)[::-1] for line in (ROOT / "MANIFEST.sha256").read_text().splitlines())
    if set(files) != set(manifest):
        raise ValueError("Manifest and current source-file inventory differ")
    with zipfile.ZipFile(ROOT / "submission.zip") as source:
        if len(source.namelist()) != len(files) or set(source.namelist()) != set(files):
            raise ValueError("ZIP inventory differs from the manifest")
        if source.testzip() is not None:
            raise ValueError("ZIP CRC failure")
        for name, path in files.items():
            if source.read(name) != path.read_bytes():
                raise ValueError(f"ZIP contains stale bytes: {name}")
            if hashlib.sha256(source.read(name)).hexdigest() != manifest[name]:
                raise ValueError(f"Hash mismatch: {name}")
    digest = hashlib.sha256((ROOT / "submission.zip").read_bytes()).hexdigest()
    if (ROOT / "submission.zip.sha256").read_text().split()[0] != digest:
        raise ValueError("Archive checksum differs")
    print(json.dumps({"archive": "submission.zip", "entries": len(files), "sha256": digest}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=("audit", "archive", "verify-archive"))
    operation = parser.parse_args().operation
    {"audit": audit, "archive": archive, "verify-archive": verify_archive}[operation]()
