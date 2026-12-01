#!/usr/bin/env python3
"""Static fidelity checks. This never runs Lean or claims kernel verification."""
import argparse
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"


def uncomment(source):
    """Remove nested Lean comments before scanning executable source tokens."""
    out, i, level = [], 0, 0
    while i < len(source):
        if source.startswith("/-", i):
            level += 1
            i += 2
        elif level and source.startswith("-/", i):
            level -= 1
            i += 2
            out.append(" ")
        elif level:
            i += 1
        elif source.startswith("--", i):
            j = source.find("\n", i)
            i = len(source) if j < 0 else j
        else:
            out.append(source[i])
            i += 1
    assert level == 0, "unclosed Lean block comment"
    return "".join(out)


def statement(source, name):
    matches = re.findall(r"^theorem " + re.escape(name) + r"\b([\s\S]*?) := by", source, re.M)
    assert len(matches) == 1, name
    return " ".join(uncomment(matches[0]).split())


def shared(source):
    first = "-- BEGIN SHARED DEFINITIONS\n"
    last = "-- END SHARED DEFINITIONS\n"
    assert source.count(first) == source.count(last) == 1
    return source[source.index(first):source.index(last)+len(last)]


def run(schema=None):
    targets = json.loads((ROOT / "checks/targets.json").read_text())
    challenge = (LEAN / "palomar/ExactStar/Challenge.lean").read_text()
    solution = (LEAN / "palomar/ExactStar/Solution.lean").read_text()
    definitions = (LEAN / "ExactStar/Defs.lean").read_text()
    assert shared(definitions) == shared(challenge)
    imports = re.findall(r"^(?:public )?import (.*)$", uncomment(challenge), re.M)
    assert imports == ["Mathlib"], imports
    for target in targets:
        library = (LEAN / f"ExactStar/{target['module']}.lean").read_text()
        name = target["name"]
        assert statement(library, name) == statement(challenge, name) == statement(solution, name), name
    names = ["ExactStarChallenge." + t["name"] for t in targets]
    theorem_map = (ROOT / "docs/THEOREM_MAP.md").read_text()
    assert re.findall(r"`(ExactStarChallenge\.\w+)`", theorem_map) == names
    config = json.loads((LEAN / "palomar/ExactStar/comparator.json").read_text())
    assert config["theorem_names"] == names
    assert config["definition_names"] == []
    assert set(config["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
    assert config["enable_nanoda"] is True
    assert re.findall(r"^theorem (\w+)", solution, re.M) == [t["name"] for t in targets]
    placeholders = re.findall(r"\bsorry\b", uncomment(challenge))
    assert len(placeholders) == len(targets) == 20
    assert not re.search(r"\b(sorry|admit|sorryAx|axiom)\b", uncomment(shared(challenge)))
    proof_files = sorted((LEAN / "ExactStar").glob("*.lean")) + [LEAN / "palomar/ExactStar/Solution.lean"]
    for path in proof_files:
        text = uncomment(path.read_text())
        assert not re.search(r"\b(sorry|admit|sorryAx|axiom|native_decide|unsafe)\b", text), path
    audit = (LEAN / "scripts/Audit.lean").read_text()
    expected_imports = {"ExactStar." + p.stem for p in (LEAN / "ExactStar").glob("*.lean")} | {"ExactStar.Solution"}
    assert set(re.findall(r"^import all (.*)$", audit, re.M)) == expected_imports
    for target in targets:
        assert "``ExactStar." + target["name"] in audit
        assert "``ExactStarChallenge." + target["name"] in audit
    toolchain = (LEAN / "lean-toolchain").read_text().strip()
    assert toolchain == "leanprover/lean4:v4.37.0-rc1"
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    schema_result = "not requested; use --schema for registry validation"
    if schema:
        import yaml
        import jsonschema
        metadata = yaml.safe_load((LEAN / "palomar/ExactStar/formalization.yaml").read_text())
        jsonschema.validate(metadata, json.loads(Path(schema).read_text()))
        assert [v["lean"] for v in metadata["alignment"]["statements"]] == names
        schema_result = {"status": "passed", "schema_sha256": hashlib.sha256(Path(schema).read_bytes()).hexdigest()}
    result = {
        "independent_Challenge_targets": len(targets),
        "matching_library_Challenge_Solution_statements": len(targets),
        "shared_definitions": "byte-identical",
        "proof_source_files_scanned": len(proof_files),
        "admitted_library_or_Solution_proofs": 0,
        "custom_axiom_declarations": 0,
        "deliberate_Challenge_placeholders": len(placeholders),
        "Challenge_imports": imports,
        "audit_import_coverage": "complete; execution recorded separately",
        "lean_toolchain": toolchain,
        "mathlib_commit": mathlib["rev"],
        "metadata_schema": schema_result,
        "status": "static source checks passed; see the separate executed verification receipt"
    }
    receipt_path = ROOT / "checks/kernel-verification.json"
    if receipt_path.is_file():
        executed = json.loads(receipt_path.read_text())
        assert executed["status"] == "passed"
        for name, digest in executed["source_sha256"].items():
            assert hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest, name
        result["audit_import_coverage"] = "complete; executed whole-library audit recorded"
        result["status"] = "static checks pass; executed Lean and NanoDa receipt matches all Lean sources"
    return result



if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--schema", type=Path)
    args = parser.parse_args()
    print(json.dumps(run(args.schema), indent=2))
