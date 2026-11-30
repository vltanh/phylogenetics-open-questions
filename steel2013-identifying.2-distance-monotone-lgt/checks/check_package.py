#!/usr/bin/env python3
"""Static package checks only: this does not elaborate or compile Lean."""
import argparse
import hashlib
import importlib.util
import json
import re
import sys
import tomllib
import zipfile
from pathlib import Path

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]


def uncomment(text):
    """Remove nested Lean block comments and line comments for the admission scan."""
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    assert depth == 0, "Unclosed Lean comment"
    return "".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-archive", action="store_true")
    args = parser.parse_args()
    spec = importlib.util.spec_from_file_location("sync", ROOT / "lean/scripts/sync_challenge_defs.py")
    sync = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(sync)
    for path, expected in sync.outputs().items():
        assert path.read_text() == expected, f"Stale generated file: {path}"
    challenge = ROOT / "lean/palomar/DistanceLGT/Challenge.lean"
    theorem_count = 0
    proof_files = []
    for path in sorted((ROOT / "lean").rglob("*.lean")):
        text = uncomment(path.read_text())
        if path == challenge:
            assert len(re.findall(r"\bsorry\b", text)) == len(sync.TARGETS)
            assert "import DistanceLGT" not in text
            continue
        assert not re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe)\b", text), path
        assert "import DistanceLGT.Challenge" not in text, path
        theorem_count += len(re.findall(r"^theorem ", text, re.M))
        proof_files.append(str(path.relative_to(ROOT)))
    meta_path = ROOT / "lean/palomar/DistanceLGT/formalization.yaml"
    meta = yaml.safe_load(meta_path.read_text())
    schema_path = ROOT / "checks/formalization-v0.4.schema.json"
    schema = json.loads(schema_path.read_text())
    jsonschema.Draft7Validator(schema).validate(meta)
    assert meta["version"] == "v0.4"
    assert "uncompiled" in meta["review"]["status"]
    assert "axioms" not in meta["status"], "Do not invent an extracted axiom inventory"
    assert len(meta["status"]["main_results"]) == len(sync.TARGETS)
    names = {r["declaration"] for r in meta["status"]["main_results"]}
    assert names == {"DistanceLGTChallenge." + n for n in sync.TARGETS}
    for result in meta["status"]["main_results"]:
        assert "axioms" not in result
        assert (ROOT / result["file"]).exists()
    config = json.loads((ROOT / "lean/palomar/DistanceLGT/comparator.json").read_text())
    assert set(config["theorem_names"]) == names
    assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    toolchain = (ROOT / "lean/lean-toolchain").read_text().strip()
    assert toolchain == "leanprover/lean4:v4.37.0-rc1"
    lake = tomllib.loads((ROOT / "lean/lakefile.toml").read_text())
    assert lake["require"][0]["rev"] == "v4.37.0-rc1"
    manifest = json.loads((ROOT / "lean/lake-manifest.json").read_text())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    report = {
        "scope": "static source and package review; no Lean compilation",
        "palomar_target_count": len(sync.TARGETS),
        "nonchallenge_theorem_declarations_including_aliases": theorem_count,
        "proof_files_scanned": proof_files,
        "admissions_outside_challenge": 0,
        "shared_definitions_and_target_types_match": True,
        "metadata_v04_schema_valid": True,
        "schema_source": "https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json",
        "schema_sha256": hashlib.sha256(schema_path.read_bytes()).hexdigest(),
        "toolchain": toolchain,
        "mathlib_commit": mathlib["rev"],
        "lean_compiled": False,
        "comparator_run": False,
        "axiom_inventory_extracted": False,
        "external_submission_performed": False,
    }
    (ROOT / "checks/package-report.json").write_text(json.dumps(report, indent=2) + "\n")
    if args.check_archive:
        spec = importlib.util.spec_from_file_location("build", ROOT / "submission/build.py")
        build = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(build)
        expected = build.source_files()
        lines = []
        for path in expected:
            rel = path.relative_to(ROOT).as_posix()
            lines.append(hashlib.sha256(path.read_bytes()).hexdigest() + "  " + rel)
        assert (ROOT / "submission/MANIFEST.sha256").read_text() == "\n".join(lines) + "\n"
        archive = ROOT / "submission/palomar-submission.zip"
        checksum = hashlib.sha256(archive.read_bytes()).hexdigest()
        assert (ROOT / "submission/SHA256SUMS").read_text() == checksum + "  palomar-submission.zip\n"
        with zipfile.ZipFile(archive) as z:
            wanted = expected + [ROOT / "submission/MANIFEST.sha256"]
            assert sorted(z.namelist()) == sorted(p.relative_to(ROOT).as_posix() for p in wanted)
            for path in wanted:
                assert z.read(path.relative_to(ROOT).as_posix()) == path.read_bytes()
    print(json.dumps({k: v for k, v in report.items() if k != "proof_files_scanned"}, indent=2))


if __name__ == "__main__":
    main()
