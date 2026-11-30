#!/usr/bin/env python3
"""Check draft-package interfaces and integration; never compiles Lean."""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

import yaml

ROOT = Path(__file__).resolve().parents[2]
PACKAGES = (
    ("pevzner1992.2-one-letter-star-hardness", "StarGuide", 11,
     "checks/check_package.py", ("pevzner1992.2",)),
    ("jansson2012-complexity.6-common-outgroup", "CommonOutgroup", 22,
     "lean/scripts/check_package.py", ("jansson2012-complexity.6",)),
    ("wawerka2021.2-switching-pruning", "SwitchingPruning", 17,
     "lean/scripts/check_package.py", ("wawerka2021.2", "wawerka2022.2")),
)


def strip_comments(text: str) -> str:
    output, depth, pos = [], 0, 0
    while pos < len(text):
        if text.startswith("/-", pos):
            depth += 1
            pos += 2
        elif depth and text.startswith("-/", pos):
            depth -= 1
            pos += 2
        elif depth:
            pos += 1
        elif text.startswith("--", pos):
            end = text.find("\n", pos)
            pos = len(text) if end < 0 else end
        else:
            output.append(text[pos])
            pos += 1
    assert depth == 0, "Unclosed Lean comment"
    return "".join(output)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--schema", type=Path)
    args = parser.parse_args()
    validator = None
    schema_hash = None
    if args.schema:
        import jsonschema
        schema_bytes = args.schema.read_bytes()
        schema_hash = hashlib.sha256(schema_bytes).hexdigest()
        validator = jsonschema.Draft202012Validator(json.loads(schema_bytes))
    with (ROOT / "questions.tsv").open() as handle:
        questions = {r["id"]: r for r in csv.DictReader(handle, delimiter="\t")}
    with (ROOT / "drafts.tsv").open() as handle:
        drafts = {r["Directory"]: r for r in csv.DictReader(handle, delimiter="\t")}
    records = []
    for directory, namespace, count, checker, ids in PACKAGES:
        package = ROOT / "drafts" / directory
        command = [sys.executable, str(package / checker)]
        if args.schema and namespace == "StarGuide":
            command += ["--schema", str(args.schema.resolve())]
        checked = subprocess.run(command, cwd=package, check=True,
                                 capture_output=True, text=True)
        local_report = json.loads(checked.stdout)
        lean = package / "lean"
        palomar = lean / "palomar" / namespace
        metadata = yaml.safe_load((palomar / "formalization.yaml").read_text())
        config = json.loads((palomar / "comparator.json").read_text())
        if validator:
            validator.validate(metadata)
        assert len(config["theorem_names"]) == count
        assert [s["lean"] for s in metadata["alignment"]["statements"]] == config["theorem_names"]
        assert all(s["status"] == "source-reviewed-uncompiled"
                   for s in metadata["alignment"]["statements"])
        assert "axioms" not in metadata["status"], "Unexecuted axiom audit must not be reported"
        assert set(config["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}
        assert config["enable_nanoda"] is True
        assert (lean / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
        lake = tomllib.loads((lean / "lakefile.toml").read_text())
        assert any(r["name"] == "mathlib" and r["rev"] == "v4.37.0-rc1" for r in lake["require"])
        manifest = json.loads((lean / "lake-manifest.json").read_text())
        mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
        assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
        for source in lean.rglob("*.lean"):
            code = strip_comments(source.read_text())
            if source.name != "Challenge.lean":
                assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", code), source
                assert not re.search(r"(?m)^import .*\.Challenge\s*$", code), source
        assert (package / "docs/paper.pdf").read_bytes().startswith(b"%PDF-")
        assert (package / "LICENSE").read_bytes() == (ROOT / "docs/LICENSE").read_bytes()
        for qid in ids:
            assert questions[qid]["status"] == "partial"
            assert f"drafts/{directory}" in questions[qid]["drafts"].split()
        assert drafts[f"drafts/{directory}"]["Review"] == "Source-reviewed (uncompiled)"
        assert not drafts[f"drafts/{directory}"]["Settles"]
        records.append({"directory": directory, "question_ids": list(ids),
                        "targets": count, "source_checks": local_report,
                        "metadata_schema_validated": bool(validator)})
    result = {"status": "passed", "packages": records,
              "total_targets": sum(r["targets"] for r in records),
              "official_schema_sha256": schema_hash,
              "lean_compiled": False, "kernel_replay_run": False,
              "axiom_audit_run": False, "comparator_run": False,
              "nanoda_run": False, "palomar_submitted": False}
    (ROOT / "tools/checks/package_round3.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": "passed", "packages": len(records),
                      "targets": result["total_targets"],
                      "metadata_schema_validated": bool(validator),
                      "Lean_compilation": "not run"}, indent=2))


if __name__ == "__main__":
    main()
