#!/usr/bin/env python3
"""Check source/package integrity without executing Lean or claiming a kernel verdict."""
from pathlib import Path
import hashlib
import json
import re

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PALOMAR = LEAN / "palomar" / "PairwiseBlob"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def statements(source):
    return {
        m.group(1): source[m.start():source.index(" := by", m.start())]
        for m in re.finditer(r"(?m)^theorem ([^\s(]+)", source)
    }


def uncomment(source):
    """Remove nested Lean block comments and line comments for the admission scan."""
    output, position, depth = [], 0, 0
    while position < len(source):
        pair = source[position:position + 2]
        if pair == "/-":
            depth += 1
            position += 2
        elif pair == "-/" and depth:
            depth -= 1
            position += 2
        elif not depth and pair == "--":
            end = source.find("\n", position)
            position = len(source) if end < 0 else end
        else:
            if not depth:
                output.append(source[position])
            position += 1
    assert depth == 0, "Unclosed block comment"
    return "".join(output)


def main():
    targets = json.loads((ROOT / "checks/targets.json").read_text())
    names = [entry["theorem"] for entry in targets]
    assert len(names) == len(set(names)) == 25
    library = {}
    for module in ["Graph", "Algebra", "Main"]:
        source = (LEAN / "PairwiseBlob" / f"{module}.lean").read_text()
        library.update(statements(source))
    assert list(library) == names

    challenge = (PALOMAR / "Challenge.lean").read_text()
    solution = (PALOMAR / "Solution.lean").read_text()
    definitions = (LEAN / "PairwiseBlob/Defs.lean").read_text()
    assert challenge.startswith(definitions + "\nnamespace PairwiseBlobChallenge")
    assert not re.search(r"(?m)^.*import .*PairwiseBlob", challenge)
    assert statements(challenge) == library == statements(solution)
    assert len(re.findall(r"\bsorry\b", uncomment(challenge))) == len(names)
    assert not re.search(r"(?m)^.*import .*\.Challenge\b", uncomment(solution))

    proof_files = sorted((LEAN / "PairwiseBlob").glob("*.lean")) + [PALOMAR / "Solution.lean"]
    forbidden = r"\b(?:sorry|admit|axiom|sorryAx|native_decide)\b"
    for path in proof_files:
        assert not re.search(forbidden, uncomment(path.read_text())), path

    comparator = json.loads((PALOMAR / "comparator.json").read_text())
    prefixed = ["PairwiseBlobChallenge." + name for name in names]
    assert comparator["theorem_names"] == prefixed
    assert comparator["challenge_module"] == "PairwiseBlob.Challenge"
    assert comparator["solution_module"] == "PairwiseBlob.Solution"
    assert set(comparator["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}
    assert comparator["enable_nanoda"] is True

    audit = (LEAN / "scripts/Audit.lean").read_text()
    imports = re.findall(r"(?m)^import all (\S+)$", audit)
    assert imports == ["PairwiseBlob." + n for n in ["Defs", "Graph", "Algebra", "Main", "Solution"]]
    assert all("``PairwiseBlob." + name in audit for name in names)
    assert all("``PairwiseBlobChallenge." + name in audit for name in names)

    metadata = yaml.safe_load((PALOMAR / "formalization.yaml").read_text())
    schema_path = ROOT / "checks/formalization-v0.4.schema.json"
    jsonschema.Draft7Validator(json.loads(schema_path.read_text())).validate(metadata)
    assert metadata["pins"]["metadata_schema_sha256"] == digest(schema_path)
    assert [a["lean"] for a in metadata["alignment"]["statements"]] == prefixed
    assert metadata["status"]["sorry_count"] == 0
    assert metadata["status"]["compilation"] == "passed"
    assert metadata["submission"]["status"] == "prepared, not submitted"

    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    assert manifest["name"] == "PairwiseBlob"
    assert (LEAN / "lean-toolchain").read_text().strip() == metadata["pins"]["lean"]
    for dependency in manifest["packages"]:
        assert re.fullmatch("[0-9a-f]{40}", dependency["rev"])
    mathlib = next(d for d in manifest["packages"] if d["name"] == "mathlib")
    assert mathlib["rev"] == metadata["pins"]["mathlib"]

    coverage = (ROOT / "COVERAGE.md").read_text()
    assert all("`" + name + "`" in coverage for name in names)
    paper = (ROOT / "docs/paper.tex").read_text()
    assert "25 independent comparison targets" in paper
    assert (ROOT / "docs/paper.pdf").read_bytes().startswith(b"%PDF-")

    result = {
        "status": "passed",
        "independent_statement_targets": len(names),
        "proof_source_files": len(proof_files),
        "source_admissions": 0,
        "intentional_challenge_placeholders": len(names),
        "definition_snapshot_identical": True,
        "statement_snapshots_identical": True,
        "metadata_schema": "v0.4",
        "metadata_schema_valid": True,
        "pinned_dependency_count": len(manifest["packages"]),
        "recorded_lean_compilation": metadata["status"]["compilation"],
        "recorded_kernel_verification": metadata["status"]["kernel_verification"],
        "recorded_axiom_audit": metadata["status"]["axiom_audit"],
        "sha256": {
            str(path.relative_to(ROOT)): digest(path)
            for path in proof_files + [PALOMAR / "Challenge.lean", PALOMAR / "comparator.json",
                                      PALOMAR / "formalization.yaml", LEAN / "scripts/Audit.lean",
                                      ROOT / "docs/paper.tex", ROOT / "docs/paper.pdf"]
        },
    }
    (ROOT / "checks/static-results.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "sha256"}, indent=2))


if __name__ == "__main__":
    main()
