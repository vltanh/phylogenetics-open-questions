#!/usr/bin/env python3
"""Static source/interface/schema validation; never invokes Lean or Lake."""
from pathlib import Path
import hashlib
import importlib.util
import json
import re
import sys
import tomllib

import jsonschema
import yaml

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
LIBRARY = "BinaryUltrametricDeletion"
DEST = LEAN / "palomar" / LIBRARY
SCHEMA_SHA = "25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce"
MATHLIB_SHA = "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def imports(text):
    return re.findall(r"(?m)^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)\s*$", text)


def main():
    spec = importlib.util.spec_from_file_location("binary_ultrametric_sync", LEAN / "scripts/sync_palomar.py")
    sync = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(sync)
    for path, expected in sync.expected().items():
        require(path.is_file() and path.read_text() == expected,
                "Source/interface drift: " + str(path.relative_to(ROOT)))
    modules, groups, defs = sync.canonical_data()
    challenge_file = DEST / "Challenge.lean"
    challenge = sync.without_comments(challenge_file.read_text())
    solution = sync.without_comments((DEST / "Solution.lean").read_text())
    require(imports(challenge) == ["Mathlib"], "Challenge must import only Mathlib")
    require(imports(solution) == [LIBRARY + ".Main"], "Solution must import only the source proof library")
    require(sync.definition_block(modules, groups) in challenge_file.read_text(),
            "Challenge does not contain the exact canonical definitions")
    require("-- BEGIN CANONICAL DEFINITIONS" not in (DEST / "Solution.lean").read_text(),
            "Solution must use original inductive types from the library, not redeclare them")
    definition_code = sync.without_comments(sync.definition_block(modules, groups))
    require(re.search(r"\b(?:theorem|lemma|sorry|admit|sorryAx)\b", definition_code) is None,
            "Independent fixed definitions contain a proof target or admission")

    target_names = [sync.CHALLENGE + "." + name for _, name, _, _, _ in sync.TARGETS]
    require(len(set(target_names)) == len(target_names), "Duplicate target names")
    comparator = json.loads((DEST / "comparator.json").read_text())
    require(comparator["theorem_names"] == target_names, "Comparator target inventory differs")
    require(comparator["definition_names"] == [], "There are no definition holes")
    require(comparator["permitted_axioms"] == sync.AXIOMS, "Unexpected permitted axioms")
    require(comparator["enable_nanoda"] is True, "Future NanoDa check must be enabled")
    require(comparator["challenge_module"] == LIBRARY + ".Challenge", "Wrong Challenge module")
    require(comparator["solution_module"] == LIBRARY + ".Solution", "Wrong Solution module")

    paths = sorted((LEAN / LIBRARY).glob("*.lean")) + sorted(DEST.glob("*.lean")) + [LEAN / "scripts/Audit.lean"]
    for path in paths:
        code = sync.without_comments(path.read_text())
        require(re.search(r"(?m)^\s*(?:(?:private|protected|noncomputable)\s+)?axiom\b", code) is None,
                "Custom axiom declaration in " + str(path.relative_to(ROOT)))
        require(re.search(r"\b(?:admit|sorryAx|unsafe|native_decide)\b", code) is None,
                "Unpermitted source token in " + str(path.relative_to(ROOT)))
        holes = len(re.findall(r"\bsorry\b", code))
        require(holes == (len(target_names) if path == challenge_file else 0),
                "Unexpected admission count in " + str(path.relative_to(ROOT)))
        require(LIBRARY + ".Challenge" not in imports(code), "A proof file imports Challenge")

    audit = sync.without_comments((LEAN / "scripts/Audit.lean").read_text())
    for path in (LEAN / LIBRARY).glob("*.lean"):
        require(f"import all {LIBRARY}.{path.stem}" in audit, "Axiom audit omits source module")
    require(f"import all {LIBRARY}.Solution" in audit, "Axiom audit omits Solution")
    for name in target_names:
        require("``" + name in audit, "Axiom audit omits target " + name)

    schema_file = DEST / "formalization-v0.4.schema.json"
    require(hashlib.sha256(schema_file.read_bytes()).hexdigest() == SCHEMA_SHA, "Schema snapshot differs")
    schema = json.loads(schema_file.read_text())
    metadata = yaml.safe_load((DEST / "formalization.yaml").read_text())
    jsonschema.Draft7Validator.check_schema(schema)
    jsonschema.Draft7Validator(schema).validate(metadata)
    require(metadata["status"]["catalogue_status"] == "Claimed", "Wrong result status")
    require(metadata["status"]["sorry_count"] == 0, "Wrong proof admission count")
    require(metadata["status"]["sorry_in_definitions"] == 0, "Wrong definition admission count")
    require("axioms" not in metadata["status"], "Do not claim observed dependencies before executing the axiom audit")
    require("uncompiled" in metadata["review"]["status"], "Verification status overstates review")
    require([r["declaration"] for r in metadata["status"]["main_results"]] == target_names,
            "Metadata target inventory differs")
    require([r["lean"] for r in metadata["alignment"]["statements"]] == target_names,
            "Alignment target inventory differs")
    for result in metadata["status"]["main_results"]:
        require((ROOT / result["file"]).is_file(), "Metadata source file missing")
        require((ROOT / result["comparator_config"]).is_file(), "Metadata Comparator file missing")

    lake = tomllib.loads((LEAN / "lakefile.toml").read_text())
    require(lake["name"] == LIBRARY, "Wrong Lake project name")
    require(lake["leanOptions"]["autoImplicit"] is False, "Implicit-variable discipline changed")
    require((LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1", "Toolchain differs")
    require(any(r["name"] == "mathlib" and r["rev"] == "v4.37.0-rc1" for r in lake["require"]), "Mathlib release differs")
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    require(manifest["name"] == LIBRARY, "Manifest project name differs")
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    require(mathlib["rev"] == MATHLIB_SHA and mathlib["inputRev"] == "v4.37.0-rc1", "Mathlib commit differs")
    palomar = next(p for p in lake["lean_lib"] if p["name"] == "Palomar")
    require(palomar["srcDir"] == "palomar" and set(palomar["roots"]) == {LIBRARY + ".Challenge", LIBRARY + ".Solution"}, "Palomar Lake roots differ")

    print(json.dumps({
        "status": "static validation passed", "canonical_definitions": len(defs),
        "exact_target_headers": len(target_names), "lean_source_files_scanned": len(paths),
        "intentional_challenge_holes": len(target_names), "admissions_outside_challenge": 0,
        "metadata_schema": "official v0.4 snapshot", "schema_sha256": SCHEMA_SHA,
        "lean_compilation": "not run", "kernel_check": "not run", "executable_axiom_audit": "not run",
        "comparator_and_nanoda": "not run", "external_submission": "not performed",
        "archive_validation": "separate package.py check",
    }, indent=2))


if __name__ == "__main__":
    main()
