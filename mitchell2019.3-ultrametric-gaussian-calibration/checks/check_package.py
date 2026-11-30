#!/usr/bin/env python3
"""Static source/metadata checks. Does not elaborate Lean or run a kernel."""
from __future__ import annotations
import hashlib
import json
from pathlib import Path
import re
import sys
import jsonschema
import yaml

ROOT = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(__file__).resolve().parents[1]


def strip_comments(text):
    result = []
    i = depth = 0
    while i < len(text):
        if text[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth and text[i:i+2] == "-/":
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text[i:i+2] == "--":
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        else:
            result.append(text[i])
            i += 1
    assert depth == 0, "Unclosed Lean comment"
    return "".join(result)


def signatures(text):
    text = strip_comments(text)
    found = re.findall(r"\btheorem\s+([A-Za-z0-9_'\u0080-\uffff]+)\s*(.*?)\s*:=", text, re.S)
    return {name: re.sub(r"\s+", " ", statement).strip() for name, statement in found}


def main():
    schema_path = ROOT / "checks/formalization-v0.4.schema.json"
    if not schema_path.exists():
        schema_path = Path("/tmp/phylo-formalization-v0.4.schema.json")
    schema = json.loads(schema_path.read_text())
    reports = []
    for config_path in ROOT.glob("lean/palomar/*/comparator.json"):
        config = json.loads(config_path.read_text())
        module = config_path.parent
        challenge = module / "Challenge.lean"
        solution = module / "Solution.lean"
        ch = signatures(challenge.read_text())
        so = signatures(solution.read_text())
        names = [x.rsplit(".", 1)[-1] for x in config["theorem_names"]]
        assert len(names) == len(set(names)), "Duplicate comparator targets"
        for name in names:
            assert name in ch and name in so, (name, "missing")
            assert ch[name] == so[name], (name, "statement mismatch", ch[name], so[name])
        metadata = yaml.safe_load((module / "formalization.yaml").read_text())
        jsonschema.Draft7Validator(schema).validate(metadata)
        permitted = set(config.get("permitted_axioms", []))
        assert permitted <= {"propext", "Quot.sound", "Classical.choice"}
        assert config.get("enable_nanoda") is True
        reports.append({"module": module.name, "targets": len(names), "schema": "v0.4",
                        "signatures_equal": True})
    assert reports, "Missing comparator configuration"
    proof_files = []
    for path in ROOT.glob("lean/**/*.lean"):
        if ".lake" in path.parts or path.name == "Challenge.lean":
            continue
        source = strip_comments(path.read_text())
        bad = re.search(r"\b(sorry|admit|axiom|native_decide)\b", source)
        assert bad is None, (str(path.relative_to(ROOT)), bad.group() if bad else "")
        proof_files.append(path.relative_to(ROOT).as_posix())
    report = {"kind": "Static source review only; no Lean elaboration or kernel execution",
              "palomar": reports, "checked_proof_files": proof_files,
              "schema_sha256": hashlib.sha256(schema_path.read_bytes()).hexdigest(),
              "source_placeholder_scan": "passed"}
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
