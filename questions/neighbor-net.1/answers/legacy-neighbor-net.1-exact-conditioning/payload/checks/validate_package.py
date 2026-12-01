#!/usr/bin/env python3
"""Static Palomar validation, deliberately without invoking Lean or Lake.

Checks exact source synchronization, independent challenge imports, fixed
definitions and theorem headers, source admissions, metadata schema, and
pinned dependencies. It does not check elaboration, proofs, executable axiom
dependencies, Comparator, NanoDa, or the separately generated archive.

Requires Python 3.11+, PyYAML and jsonschema.
"""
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
DEST = LEAN / "palomar" / "NeighborConditioning"
SCHEMA_SHA256 = "25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce"
MATHLIB_REVISION = "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def load_synchronizer():
    path = LEAN / "scripts" / "sync_palomar.py"
    spec = importlib.util.spec_from_file_location("neighbor_palomar_sync", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def imports(text):
    return re.findall(r"(?m)^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)\s*$", text)


def main():
    sync = load_synchronizer()
    generated = sync.expected()
    for path, expected in generated.items():
        require(path.exists(), f"Missing generated interface: {path.relative_to(ROOT)}")
        require(path.read_text() == expected,
                f"Source/interface drift: {path.relative_to(ROOT)}; run sync_palomar.py")

    challenge_path = DEST / "Challenge.lean"
    challenge = sync.without_comments(challenge_path.read_text())
    solution = sync.without_comments((DEST / "Solution.lean").read_text())
    require(imports(challenge) == ["Mathlib"], "Challenge must import only Mathlib")
    require(imports(solution) == ["NeighborConditioning.Main"],
            "Solution must import the proof library without importing Challenge")
    require(re.search(r"\bNeighborConditioning\.", challenge) is None,
            "Challenge depends on proof-library constants")
    for name, text in (("Challenge", challenge), ("Solution", solution)):
        require("open scoped BigOperators Matrix.Norms.L2Operator" in text,
                f"Missing explicit Euclidean matrix-norm scope in {name}")
        require("variable {I J : Type*} [Fintype I] [Fintype J]" in text,
                f"Missing finite-index context in {name}")

    modules, definitions = sync.canonical_data()
    canonical = sync.definition_block(definitions)
    for name in ("Challenge.lean", "Solution.lean"):
        text = (DEST / name).read_text()
        require(canonical in text, f"Canonical definition mismatch in {name}")
    require(re.search(r"\b(?:sorry|admit|sorryAx)\b", sync.without_comments(canonical)) is None,
            "A canonical definition contains an admission")

    theorem_names = [sync.qualified(module, name) for module, name, _, _ in sync.TARGETS]
    comparator = json.loads((DEST / "comparator.json").read_text())
    require(comparator["theorem_names"] == theorem_names, "Comparator target list mismatch")
    require(comparator["definition_names"] == [], "Fixed definitions must not be holes")
    require(comparator["permitted_axioms"] == sync.AXIOMS, "Unexpected permitted axioms")
    require(comparator["enable_nanoda"] is True, "NanoDa should be enabled for a future run")
    require(len(set(theorem_names)) == 30, "Expected thirty distinct target declarations")

    lean_paths = sorted((LEAN / "NeighborConditioning").glob("*.lean"))
    lean_paths += sorted(DEST.glob("*.lean"))
    lean_paths += [LEAN / "scripts" / "Audit.lean"]
    challenge_holes = 0
    for path in lean_paths:
        code = sync.without_comments(path.read_text())
        require(re.search(r"(?m)^\s*(?:(?:private|protected|noncomputable)\s+)?axiom\b", code) is None,
                f"Custom axiom declaration in {path.relative_to(ROOT)}")
        require(re.search(r"\b(?:admit|sorryAx|native_decide)\b", code) is None,
                f"Forbidden proof shortcut in {path.relative_to(ROOT)}")
        holes = len(re.findall(r"\bsorry\b", code))
        if path == challenge_path:
            challenge_holes = holes
        else:
            require(holes == 0, f"Admission outside Challenge: {path.relative_to(ROOT)}")
            require("NeighborConditioning.Challenge" not in imports(code),
                    f"Proof source imports Challenge: {path.relative_to(ROOT)}")
    require(challenge_holes == len(theorem_names), "Unexpected Challenge hole count")

    audit = sync.without_comments((LEAN / "scripts" / "Audit.lean").read_text())
    required_audit_imports = {
        "NeighborConditioning.Core", "NeighborConditioning.Spectral",
        "NeighborConditioning.Certificates", "NeighborConditioning.Main",
        "NeighborConditioning.Solution",
    }
    require(required_audit_imports.issubset(set(imports(audit))),
            "Future axiom audit omits a proof module")
    for module in required_audit_imports:
        require(f"import all {module}" in audit, f"Audit hides proofs of {module}")
    for name in theorem_names:
        require("``" + name in audit, f"Audit omits target {name}")

    schema_path = DEST / "formalization-v0.4.schema.json"
    require(hashlib.sha256(schema_path.read_bytes()).hexdigest() == SCHEMA_SHA256,
            "The included official v0.4 schema differs from its audited snapshot")
    schema = json.loads(schema_path.read_text())
    metadata = yaml.safe_load((DEST / "formalization.yaml").read_text())
    jsonschema.Draft7Validator.check_schema(schema)
    jsonschema.Draft7Validator(schema).validate(metadata)
    require(metadata["version"] == "v0.4", "Wrong formalization metadata version")
    require(metadata["status"]["sorry_count"] == 0, "Incorrect proof-library admission count")
    require(metadata["status"]["sorry_in_definitions"] == 0,
            "Incorrect definition-admission count")
    require("axioms" not in metadata["status"],
            "Do not report observed axiom dependencies before executing the audit")
    require(metadata["status"]["catalogue_status"] == "Partial", "Wrong catalogue status")
    require(metadata["status"]["scoped_result_status"] == "Claimed", "Wrong scoped status")
    require([item["declaration"] for item in metadata["status"]["main_results"]] == theorem_names,
            "Metadata target inventory mismatch")
    require([item["lean"] for item in metadata["alignment"]["statements"]] == theorem_names,
            "Metadata alignment inventory mismatch")
    require("uncompiled" in metadata["review"]["status"], "Verification status overstates review")
    for item in metadata["status"]["main_results"]:
        require((ROOT / item["file"]).is_file(), f"Missing metadata source {item['file']}")
        require((ROOT / item["comparator_config"]).is_file(), "Missing comparator configuration")
        require(item["sorry_count"] == 0, "Incorrect Solution admission count")

    lake = tomllib.loads((LEAN / "lakefile.toml").read_text())
    require((LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1",
            "Unexpected Lean toolchain")
    require(lake["leanOptions"]["autoImplicit"] is False, "Implicit variable discipline changed")
    require(any(requirement["name"] == "mathlib" and requirement["rev"] == "v4.37.0-rc1"
                for requirement in lake["require"]), "Unexpected mathlib release")
    palomar = next(library for library in lake["lean_lib"] if library["name"] == "Palomar")
    require(palomar["srcDir"] == "palomar", "Unexpected Palomar source directory")
    require(set(palomar["roots"]) == {"NeighborConditioning.Challenge", "NeighborConditioning.Solution"},
            "Lake does not include both independent Palomar roots")
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    mathlib = next(package for package in manifest["packages"] if package["name"] == "mathlib")
    require(mathlib["rev"] == MATHLIB_REVISION and mathlib["inputRev"] == "v4.37.0-rc1",
            "Unexpected pinned mathlib commit")

    print(json.dumps({
        "status": "static validation passed",
        "canonical_definitions": len(definitions),
        "exact_target_headers": len(theorem_names),
        "intentional_challenge_holes": challenge_holes,
        "lean_source_files_scanned": len(lean_paths),
        "admissions_outside_challenge": 0,
        "custom_axiom_declarations": 0,
        "metadata_schema": "official v0.4 snapshot",
        "schema_sha256": SCHEMA_SHA256,
        "lean_compilation": "not run",
        "kernel_check": "not run",
        "executable_axiom_audit": "not run",
        "comparator_and_nanoda": "not run",
        "external_submission": "not performed",
        "archive_validation": "separate packaging step",
    }, indent=2))


if __name__ == "__main__":
    main()
