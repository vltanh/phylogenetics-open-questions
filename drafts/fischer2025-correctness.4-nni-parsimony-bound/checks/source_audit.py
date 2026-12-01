#!/usr/bin/env python3
"""Check package correspondence without invoking Lean or claiming elaboration."""
from pathlib import Path
import argparse
import hashlib
import json
import re


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PALOMAR = LEAN / "palomar" / "NNIParsimony"


def shared(text):
    return text.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split(
        "-- END SHARED DEFINITIONS", 1)[0]


def signature(text, name):
    hit = re.search(r"^theorem " + re.escape(name) + r"\b[\s\S]*?(?=\s*:=\s*by)", text, re.M)
    assert hit is not None, name
    return " ".join(hit.group(0).split())


def uncomment(text):
    text = re.sub(r"/-[\s\S]*?-/", "", text)
    return re.sub(r"--[^\n]*", "", text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--schema", type=Path, help="optional local formalization.yaml v0.4 schema")
    args = parser.parse_args()
    config = json.loads((PALOMAR / "comparator.json").read_text())
    targets = json.loads((ROOT / "checks" / "target-map.json").read_text())
    defs = (LEAN / "NNIParsimony" / "Defs.lean").read_text()
    challenge = (PALOMAR / "Challenge.lean").read_text()
    solution = (PALOMAR / "Solution.lean").read_text()
    assert shared(defs) == shared(challenge), "shared definitions changed"
    expected = ["NNIParsimonyChallenge." + t["name"] for t in targets]
    assert config["theorem_names"] == expected
    assert config["challenge_module"] == "NNIParsimony.Challenge"
    assert config["solution_module"] == "NNIParsimony.Solution"
    assert config["definition_names"] == []
    assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    assert config["enable_nanoda"] is True
    for target in targets:
        name = target["name"]
        proof = (LEAN / "NNIParsimony" / (target["module"] + ".lean")).read_text()
        assert signature(challenge, name) == signature(solution, name) == signature(proof, name), name
        assert "exact NNIParsimony." + name + " " in solution, name
    files = sorted(LEAN.rglob("*.lean"))
    proofs = [p for p in files if p.name != "Challenge.lean"]
    banned = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide)\b")
    for path in proofs:
        assert not banned.search(uncomment(path.read_text())), str(path)
    assert len(re.findall(r"\bsorry\b", uncomment(challenge))) == len(targets)
    imports = 0
    for path in files:
        for module in re.findall(r"^import (NNIParsimony\.\w+)$", path.read_text(), re.M):
            rel = Path(*module.split(".")).with_suffix(".lean")
            assert (LEAN / rel).is_file() or (LEAN / "palomar" / rel).is_file(), module
            imports += 1
    assert (LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    assert 'rev = "v4.37.0-rc1"' in (LEAN / "lakefile.toml").read_text()
    required = ["README.md", "SOURCES.md", "SUBMISSION.md", "docs/paper.tex", "docs/paper.pdf",
                "checks/verification.json", "lean/palomar/NNIParsimony/formalization.yaml"]
    for path in required:
        assert (ROOT / path).is_file(), path
    schema_status = "not-requested"
    if args.schema:
        import yaml
        import jsonschema
        metadata = yaml.safe_load((PALOMAR / "formalization.yaml").read_text())
        jsonschema.validate(metadata, json.loads(args.schema.read_text()))
        assert len(metadata["alignment"]["statements"]) == len(targets)
        schema_status = "passed"
    audit_path = ROOT / "checks" / "source-audit.json"
    prior = json.loads(audit_path.read_text()) if audit_path.exists() else {}
    pdf_digest = hashlib.sha256((ROOT / "docs" / "paper.pdf").read_bytes()).hexdigest()
    pdf_review = prior.get("pdf_review", {})
    if pdf_review.get("sha256") != pdf_digest:
        pdf_review = {"sha256": pdf_digest, "review": "visual review required for this PDF"}
    receipt = {
        "status": "passed",
        "kind": "static source and package correspondence; not Lean elaboration",
        "theorem_targets": len(targets),
        "shared_definitions_identical": True,
        "challenge_holes_intentional": len(targets),
        "proof_source_holes": 0,
        "added_axiom_declarations": 0,
        "lean_source_files": len(files),
        "local_imports_resolved": imports,
        "metadata_schema": schema_status,
        "pdf_review": pdf_review,
        "lean_compiled_by_this_check": False,
        "comparator_run_by_this_check": False,
        "nanoda_run_by_this_check": False,
        "kernel_axiom_audit_run_by_this_check": False,
        "research_checkpoint": {"file": "RESEARCH_CHECKPOINT.md",
                                "status": "retired mathematical rediscovery; Qian-Wu-Xie prior art",
                                "included_in_paper_or_palomar_claims": False,
                                "concrete_structural_lean_proof": False},
        "correlation_extension": {"module": "NNIParsimony.Correlation",
                                  "literal_endpoint_fitch_enumeration": True,
                                  "new_unproved_structural_interface": False,
                                  "targets": 11,
                                  "recognition_conclusion_attributed_to_prior_work": True},
        "source_sha256": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                          for p in files},
    }
    (ROOT / "checks" / "source-audit.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({k: v for k, v in receipt.items() if k != "source_sha256"}, indent=2))


if __name__ == "__main__":
    main()
