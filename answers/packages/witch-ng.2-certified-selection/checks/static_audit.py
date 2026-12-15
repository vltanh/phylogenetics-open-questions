#!/usr/bin/env python3
"""Audit exact package text and metadata without invoking Lean or Lake.

Optionally pass the formalization.yaml v0.4 JSON schema as the first argument.
This checks the statements and shared definitions.
"""
from pathlib import Path
import json
import re
import sys
import tomllib


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PAL = LEAN / "palomar/CertifiedSelection"
PIN = "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"


def shared(text):
    return text.split("-- BEGIN SHARED DEFINITIONS", 1)[1].split("-- END SHARED DEFINITIONS", 1)[0]


def declarations(text):
    result = {}
    for chunk in re.split(r"(?m)(?=^theorem\s)", text):
        match = re.match(r"theorem\s+(\w+)\b[\s\S]*? := by", chunk)
        if match:
            result[match.group(1)] = " ".join(match.group(0).split())
    return result


def main():
    challenge = (PAL / "Challenge.lean").read_text()
    solution = (PAL / "Solution.lean").read_text()
    definitions = (LEAN / "CertifiedSelection/Defs.lean").read_text()
    main_source = (LEAN / "CertifiedSelection/Main.lean").read_text()
    assert all(t.startswith("module\n") for t in (challenge, solution, definitions, main_source))
    assert shared(challenge) == shared(definitions), "shared definition drift"
    assert "noncomputable section" in shared(definitions)
    assert re.findall(r"(?m)^public import\s+([^\n]+)", challenge) == ["Mathlib"]
    assert re.findall(r"(?m)^public import\s+([^\n]+)", solution) == ["CertifiedSelection.Main"]
    config = json.loads((PAL / "comparator.json").read_text())
    assert config["challenge_module"] == "CertifiedSelection.Challenge"
    assert config["solution_module"] == "CertifiedSelection.Solution"
    wanted = [name.split(".")[-1] for name in config["theorem_names"]]
    assert all(name.startswith("CertifiedSelectionChallenge.") for name in config["theorem_names"])
    c, s, library = declarations(challenge), declarations(solution), declarations(main_source)
    assert list(library) == wanted, "exported target list drift"
    assert wanted and len(set(wanted)) == len(wanted)
    assert set(c) == set(s) == set(wanted)
    for name in wanted:
        assert c[name] == s[name] == library[name], name
        assert f"exact CertifiedSelection.{name}" in solution
    assert len(re.findall(r"\bsorry\b", challenge)) == len(wanted)
    for name, text in [("definitions", definitions), ("proof library", main_source), ("Solution", solution)]:
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|implemented_by)\b", text), name
    assert config["definition_names"] == []
    assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    assert config["enable_nanoda"] is True
    audit = (LEAN / "scripts/Audit.lean").read_text()
    required = next(line for line in audit.splitlines() if "let required : List Name" in line)
    assert re.findall(r"`CertifiedSelectionChallenge\.(\w+)", required) == wanted
    assert audit.endswith("#verify_pr\n") and "collectAxioms" in audit
    assert (LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    mathlib = next(item for item in manifest["packages"] if item["name"] == "mathlib")
    assert mathlib["rev"] == PIN
    lake = tomllib.loads((LEAN / "lakefile.toml").read_text())
    assert next(item for item in lake["require"] if item["name"] == "mathlib")["rev"] == PIN
    import yaml
    metadata = yaml.safe_load((PAL / "formalization.yaml").read_text())
    assert metadata["version"] == "v0.4"
    assert metadata["alignment"]["status"] == "lean-verified"
    assert metadata["review"]["status"] == "agent-reviewed"
    assert metadata["status"]["sorry_count"] == 0
    mapped = []
    for item in metadata["alignment"]["statements"]:
        assert item["status"] == "lean-verified"
        names = item["lean"] if isinstance(item["lean"], list) else [item["lean"]]
        mapped.extend(names)
    assert sorted(mapped) == sorted(config["theorem_names"]), "metadata target map drift"
    schema_result = "not supplied"
    if len(sys.argv) > 1:
        import jsonschema
        schema = json.loads(Path(sys.argv[1]).read_text())
        jsonschema.validate(metadata, schema)
        schema_result = "PASS"
    print(json.dumps({"status": "PASS", "exported_targets": len(wanted),
                      "shared_definitions": "identical",
                      "challenge_solution_library_statements": "identical",
                      "proof_admissions": 0, "intentional_challenge_holes": len(wanted),
                      "metadata_schema": schema_result}, indent=2))


if __name__ == "__main__":
    main()
