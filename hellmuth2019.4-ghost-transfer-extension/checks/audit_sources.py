"""Read-only source/interface checks. This is deliberately not a Lean checker."""
from pathlib import Path
import hashlib
import json
import re
import runpy

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PALOMAR = LEAN / "palomar" / "GhostTransfer"


def declaration_block(text, name):
    pattern = re.compile(r"^theorem " + re.escape(name) +
                         r"\b[\s\S]*?(?=^(?:(?:private )?(?:def|abbrev|theorem|structure|inductive) |@\[|end\b))", re.M)
    found = pattern.search(text)
    assert found, f"Missing theorem {name}"
    return found


def main():
    source = runpy.run_path(str(LEAN / "scripts" / "sync_palomar.py"))
    targets = source["TARGETS"]
    expected_solution = source["flatten"]()
    solution = (PALOMAR / "Solution.lean").read_text()
    challenge = (PALOMAR / "Challenge.lean").read_text()
    assert solution == expected_solution, "Solution differs from proof modules"
    expected_challenge = solution
    signatures = []
    for name in targets:
        found = declaration_block(expected_challenge, name)
        signature = found.group().split(":=", 1)[0]
        signatures.append(dict(name=name, signature=signature.strip()))
        expected_challenge = (expected_challenge[:found.start()] + signature +
                              ":= by\n  sorry\n\n" + expected_challenge[found.end():])
        other = declaration_block(challenge, name).group().split(":=", 1)[0]
        assert signature == other, f"Statement differs: {name}"
    assert challenge == expected_challenge, "Challenge changes more than target proof bodies"
    assert signatures == json.loads((LEAN / "scripts" / "target-signatures.json").read_text())
    config = json.loads((PALOMAR / "comparator.json").read_text())
    assert config["theorem_names"] == ["GhostTransferChallenge." + n for n in targets]
    definitions = re.findall(r"^(?:def|abbrev|structure|inductive) ([A-Za-z0-9_]+)", solution, re.M)
    assert config["definition_names"] == ["GhostTransferChallenge." + n for n in definitions]
    assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    assert config["enable_nanoda"] is True
    assert len(re.findall(r"\bsorry\b", challenge)) == len(targets)
    scanned = []
    for path in sorted(LEAN.rglob("*.lean")):
        if path.name == "Challenge.lean":
            continue
        text = path.read_text()
        assert not re.search(r"\b(?:sorry|admit|native_decide)\b", text), path
        assert not re.search(r"^\s*(?:unsafe\s+)?(?:axiom|constant)\s", text, re.M), path
        scanned.append(str(path.relative_to(ROOT)))
    import yaml
    import jsonschema
    metadata = yaml.safe_load((PALOMAR / "formalization.yaml").read_text())
    schema = json.loads((PALOMAR / "formalization-v0.4.schema.json").read_text())
    jsonschema.Draft202012Validator(schema).validate(metadata)
    assert metadata["status"]["sorry_count"] == 0
    assert len(metadata["alignment"]["statements"]) == len(targets)
    assert "uncompiled" in metadata["status"]["scope"]
    assert "Partial" in (ROOT / "README.md").read_text()
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    assert manifest["name"] == "GhostTransfer"
    assert next(p for p in manifest["packages"] if p["name"] == "mathlib")["inputRev"] == "v4.37.0-rc1"
    report = dict(verification="source checks only; no Lean compilation or kernel execution",
                  target_signatures=len(targets), identical_definitions=len(definitions),
                  challenge_holes=len(targets), solution_holes=0,
                  custom_axiom_declarations=0, metadata_schema="v0.4 valid",
                  proof_modules=len(source["MODULES"]),
                  solution_sha256=hashlib.sha256(solution.encode()).hexdigest(),
                  checked_files=scanned)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
