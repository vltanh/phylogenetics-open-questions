#!/usr/bin/env python3
"""Source/package checks only. Does not invoke Lean or certify elaboration."""
from pathlib import Path
import hashlib
import json
import re
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def uncomment(text):
    """Remove nested Lean block comments and line comments before token scan."""
    out = []
    i = depth = 0
    while i < len(text):
        pair = text[i:i+2]
        if pair == "/-":
            depth += 1
            i += 2
        elif depth and pair == "-/":
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif pair == "--":
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    assert depth == 0, "unterminated source comment"
    return "".join(out)


def main():
    sync = ROOT / "lean/scripts/sync_challenge_defs.py"
    subprocess.run([sys.executable, str(sync), "--check"], check=True)
    targets = runpy.run_path(str(sync))["TARGETS"]
    proof_files = sorted((ROOT / "lean/MaximumWidth").glob("*.lean"))
    proof_files += sorted((ROOT / "lean/WidthHeight").glob("*.lean"))
    proof_files += [ROOT / "lean/palomar/WidthHeight/Solution.lean"]
    forbidden = re.compile(r"\b(?:sorry|admit|sorryAx|native_decide|unsafe)\b|^\s*axiom\b", re.M)
    for path in proof_files:
        assert not forbidden.search(uncomment(path.read_text())), path
    challenge = uncomment((ROOT / "lean/palomar/WidthHeight/Challenge.lean").read_text())
    imports = re.findall(r"^(?:public )?import (.+)$", challenge, re.M)
    assert all(name.startswith("Mathlib.") for name in imports), imports
    assert len(re.findall(r"\bsorry\b", challenge)) == len(targets)
    expected_modules = {str(p.relative_to(ROOT / "lean")).removesuffix(".lean").replace("/", ".")
                        for p in proof_files if "palomar" not in p.parts}
    expected_modules.add("WidthHeight.Solution")
    audit = (ROOT / "lean/scripts/Audit.lean").read_text()
    assert set(re.findall(r"^import all (.+)$", audit, re.M)) == expected_modules
    config = json.loads((ROOT / "lean/palomar/WidthHeight/comparator.json").read_text())
    assert config["definition_names"] == []
    assert set(config["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}
    assert config["enable_nanoda"] is True
    provenance = json.loads((ROOT / "docs/vendor-sha256.json").read_text())
    for entry in provenance["vendored_files"] + [provenance["independent_checker"]]:
        assert hashlib.sha256((ROOT / entry["path"]).read_bytes()).hexdigest() == entry["sha256"]
    import yaml
    import jsonschema
    metadata = yaml.safe_load((ROOT / "formalization.yaml").read_text())
    assert (ROOT / "formalization.yaml").read_bytes() == (
        ROOT / "lean/palomar/WidthHeight/formalization.yaml").read_bytes()
    schema = json.loads((ROOT / "checks/formalization-v0.4.schema.json").read_text())
    jsonschema.validate(metadata, schema)
    assert "axioms" not in metadata["status"], "No unexecuted axiom result may be claimed"
    result = {"proof_files_scanned": len(proof_files), "proof_admissions": 0,
              "challenge_targets": len(targets), "challenge_imports_mathlib_only": True,
              "definition_exceptions": 0, "vendor_hashes_match": True,
              "metadata_schema": "v0.4", "lean_compiled": False,
              "comparator_run": False, "nanoda_run": False}
    (ROOT / "checks/static-results.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
