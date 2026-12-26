#!/usr/bin/env python3
"""Static source/package audit. Deliberately does not invoke Lean."""
from hashlib import sha256
from pathlib import Path
import json
import re
import jsonschema
import yaml
import sync_challenge

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "lean"
PAL = LEAN / "palomar/MultiSpam"


def strip_comments(text):
    # Nested Lean block comments and ordinary line comments.
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            i = text.find("\n", i)
            if i < 0:
                break
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def main():
    for name, expected in sync_challenge.render().items():
        assert (PAL / name).read_text() == expected, f"Regenerate {name}"
    ts = sync_challenge.targets()
    challenge = (PAL / "Challenge.lean").read_text()
    imports = re.findall(r"(?m)^(?:public )?import (.*)$", challenge)
    assert imports == ["Mathlib"]
    source_defs = sync_challenge.definitions()
    copied = challenge.split("-- BEGIN DEFINITIONS\n", 1)[1].split("-- END DEFINITIONS", 1)[0]
    assert copied == source_defs
    assert not re.search(r"(?m)^\s*(?:theorem|lemma|axiom)\b", strip_comments(copied))
    for target in ts:
        assert not re.search(r"\b" + target["name"] + r"\b", strip_comments(copied))
    assert len(re.findall(r"\bsorry\b", strip_comments(challenge))) == len(ts)
    source_files = sorted((LEAN / "MultiSpam").glob("*.lean")) + [PAL / "Solution.lean"]
    for path in source_files:
        text = strip_comments(path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", text), path
    meta = yaml.safe_load((PAL / "formalization.yaml").read_text())
    schema_path = PAL / "formalization-v0.4.schema.json"
    schema = json.loads(schema_path.read_text())
    jsonschema.validate(meta, schema)
    assert [x["lean"] for x in meta["alignment"]["statements"]] == ["MultiSpamChallenge." + t["name"] for t in ts]
    result = dict(status="PASS", targets=len(ts), definitions_byte_identical=True,
                  exact_target_headers=True, challenge_imports=imports,
                  copied_target_proofs=0, source_admissions=0, source_new_axioms=0,
                  schema_sha256=sha256(schema_path.read_bytes()).hexdigest(), schema_valid=True,
                  lean_compiled=False, comparator_run=False, nanoda_run=False)
    (ROOT / "checks/palomar-audit.json").write_text(json.dumps(result, indent=2) + "\n")
    coverage = [{k: t[k] for k in ("name", "module", "paper")} for t in ts]
    (ROOT / "checks/formal-coverage.json").write_text(json.dumps(coverage, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
