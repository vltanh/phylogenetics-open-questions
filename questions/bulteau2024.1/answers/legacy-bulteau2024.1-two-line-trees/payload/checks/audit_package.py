#!/usr/bin/env python3
"""Static source/signature/metadata audit; deliberately does not invoke Lean."""
import json
import re
import subprocess
from pathlib import Path
import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]


def signatures(text):
    result = {}
    for match in re.finditer(r"^theorem ([^\s({]+)[\s\S]*?:= by", text, re.M):
        result[match.group(1)] = match.group(0).replace(":= by", "").strip()
    return result


def main():
    p = ROOT / "lean/palomar/TwoLine"
    before = {f: (p / f).read_bytes() for f in
              ["Challenge.lean", "Solution.lean", "comparator.json"]}
    subprocess.run(["python", str(ROOT / "checks/sync_palomar.py")], check=True,
                   capture_output=True)
    assert all((p / f).read_bytes() == data for f, data in before.items()), "Generated files stale"
    solution, challenge = (p / "Solution.lean").read_text(), (p / "Challenge.lean").read_text()
    ss, cs = signatures(solution), signatures(challenge)
    assert ss == cs, "Challenge/Solution statements differ"
    comparator = json.loads((p / "comparator.json").read_text())
    assert comparator["theorem_names"] == ["TwoLineChallenge." + x for x in ss]
    for path in list((ROOT / "lean/TwoLine").glob("*.lean")) + [p / "Solution.lean"]:
        text = path.read_text()
        # Comments do not contain proof admissions; all solutions must be complete source.
        assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", text), path
    assert len(re.findall(r"\bsorry\b", challenge)) == len(ss)
    metadata = yaml.safe_load((p / "formalization.yaml").read_text())
    schema = json.loads((ROOT / "checks/formalization-v0.4.schema.json").read_text())
    jsonschema.validate(metadata, schema)
    assert [x["lean"] for x in metadata["alignment"]["statements"]] == comparator["theorem_names"]
    assert (ROOT / "docs/paper.pdf").read_bytes().startswith(b"%PDF")
    print(json.dumps({"matched_targets": len(ss), "challenge_holes": len(ss),
                      "solution_admissions": 0, "metadata_schema": "v0.4 valid",
                      "check_scope": "Static package validation"}, indent=2))


if __name__ == "__main__":
    main()
