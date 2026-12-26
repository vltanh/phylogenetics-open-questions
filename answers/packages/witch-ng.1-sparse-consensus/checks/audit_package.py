#!/usr/bin/env python3
"""Static statement/metadata audit."""
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PAL = LEAN / "palomar/SparseConsensus"


def shared(text):
    return text.split("-- BEGIN SHARED DEFINITIONS", 1)[1].split("-- END SHARED DEFINITIONS", 1)[0]


def declarations(text):
    result = {}
    for chunk in re.split(r"(?m)(?=^theorem\s)", text):
        m = re.match(r"theorem\s+(\w+)\b[\s\S]*? := by", chunk)
        if m:
            result[m.group(1)] = " ".join(m.group(0).split())
    return result


def main():
    challenge = (PAL / "Challenge.lean").read_text()
    solution = (PAL / "Solution.lean").read_text()
    definitions = (LEAN / "SparseConsensus/Defs.lean").read_text()
    assert shared(challenge) == shared(definitions), "Challenge definition drift"
    assert "import Mathlib" in challenge
    assert not re.search(r"import\s+SparseConsensus", challenge)
    assert "import SparseConsensus.Rounded" in solution and ".Challenge" not in solution
    config = json.loads((PAL / "comparator.json").read_text())
    wanted = [x.split(".")[-1] for x in config["theorem_names"]]
    c, s = declarations(challenge), declarations(solution)
    library = "\n".join(p.read_text() for p in (LEAN / "SparseConsensus").glob("*.lean"))
    lib = declarations(library)
    for name in wanted:
        assert c[name] == s[name] == lib[name], name
    assert len(re.findall(r"\bsorry\b", challenge)) == len(wanted)
    for name, text in [("library", library), ("Solution", solution)]:
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|implemented_by)\b", text), name
    assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    assert config["enable_nanoda"] is True
    assert (LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    assert next(p for p in manifest["packages"] if p["name"] == "mathlib")["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    import yaml
    metadata = yaml.safe_load((PAL / "formalization.yaml").read_text())
    assert metadata["version"] == "v0.4"
    assert metadata["alignment"]["status"] == "lean-verified"
    assert metadata["status"]["sorry_count"] == 0
    assert metadata["review"]["status"] == "agent-reviewed"
    assert set(c) == set(s) == set(wanted) and len(wanted) == len(set(wanted))
    mapped = []
    for item in metadata["alignment"]["statements"]:
        assert item["status"] == "lean-verified"
        targets = item["lean"]
        mapped.extend(targets if isinstance(targets, list) else [targets])
    assert sorted(mapped) == sorted(config["theorem_names"])
    audit = (LEAN / "scripts/Audit.lean").read_text()
    required = next(line for line in audit.splitlines() if "let required : List Name" in line)
    assert re.findall(r"`SparseConsensusChallenge\.(\w+)", required) == wanted
    assert audit.endswith("#verify_pr\n") and "collectAxioms" in audit
    # The schema path is an optional explicit command-line argument, keeping
    # this audit runnable without a workspace-specific absolute dependency.
    schema_result = "not supplied"
    if len(sys.argv) > 1:
        import jsonschema
        schema = json.loads(Path(sys.argv[1]).read_text())
        jsonschema.validate(metadata, schema)
        schema_result = "PASS"
    print(json.dumps({"targets": len(wanted), "shared_definitions": "identical",
                      "challenge_solution_library_statements": "identical",
                      "proof_admissions": 0, "metadata_schema": schema_result,
                      "scope": "declarations and metadata", "status": "PASS"}, indent=2))


if __name__ == "__main__":
    main()
