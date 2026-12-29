#!/usr/bin/env python3
"""Check the exported headers and source hygiene."""
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PALOMAR = ROOT / "palomar" / "CorrelatedToB"


def strip_comments(text):
    text = re.sub(r"/-[\s\S]*?-/", "", text)
    return re.sub(r"--[^\n]*", "", text)


def headers(text):
    return {
        m.group(1): re.sub(r"\s+", " ", m.group(0).split(" := by")[0]).strip()
        for m in re.finditer(r"theorem\s+(\w+)\b[\s\S]*? := by", strip_comments(text))
    }


def main():
    challenge = (PALOMAR / "Challenge.lean").read_text()
    solution = (PALOMAR / "Solution.lean").read_text()
    imports = re.findall(r"^public import (\S+)$", challenge, re.M)
    assert imports and all(i.startswith('CorrelatedToB.') and i.endswith('Defs') for i in imports)
    cfg = json.loads((PALOMAR / "comparator.json").read_text())
    names = [n.split(".")[-1] for n in cfg["theorem_names"]]
    ch, sh = headers(challenge), headers(solution)
    assert set(ch) == set(sh) == set(names)
    for name in names:
        assert ch[name] == sh[name], name
    files = sorted((ROOT / "CorrelatedToB").glob("*.lean")) + [PALOMAR / "Solution.lean"]
    declarations = 0
    for path in files:
        raw = path.read_text()
        clean = strip_comments(raw)
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", clean), path
        assert all(line.rstrip() == line for line in raw.splitlines()), path
        declarations += len(re.findall(r"(?m)^(?:noncomputable )?(?:def|abbrev|theorem|lemma)\s", clean))
    placeholders = len(re.findall(r"\bsorry\b", strip_comments(challenge)))
    assert placeholders == len(names)
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    assert manifest["name"] == "CorrelatedToB"
    targets = json.loads((ROOT / "scripts/targets.json").read_text())
    assert names == [row["name"] for row in targets]
    for row in targets:
        source = (ROOT / "CorrelatedToB" / (row["module"]+".lean")).read_text()
        assert "theorem " + row["name"] + " " in source
        assert chr(96) + row["source"] + chr(96) in source
    result = {
        "status": "passed",
        "kind": "static source consistency",
        "proof_files": len(files),
        "declarations": declarations,
        "independent_statement_headers": len(names),
        "shared_definition_modules": imports,
        "proof_library_and_solution_admissions": 0,
        "intentional_challenge_placeholders": placeholders,
    }
    assert result == json.loads((ROOT / "scripts/source-audit.json").read_text())
    print("PASS statement headers and source inventory")


if __name__ == "__main__":
    main()
