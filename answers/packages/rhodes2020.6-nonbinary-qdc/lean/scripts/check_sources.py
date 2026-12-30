#!/usr/bin/env python3
"""Static source checks only. This does not execute Lean, Comparator, or an axiom audit."""

from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parent.parent
PALOMAR = ROOT / "palomar/NonbinaryQDC"


def without_comments(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            i += 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    assert depth == 0, "unclosed block comment"
    return "".join(out)


def headers(text):
    return dict(re.findall(r"^theorem\s+(\w+)(.*?)(?= := by\n)", text, re.M | re.S))


def shared(text):
    begin = "-- BEGIN SHARED DEFINITIONS\n"
    end = "-- END SHARED DEFINITIONS\n"
    assert text.count(begin) == text.count(end) == 1
    return text[text.index(begin):text.index(end) + len(end)]


def main():
    defs = (ROOT / "NonbinaryQDC/Defs.lean").read_text()
    proof = (ROOT / "NonbinaryQDC/Main.lean").read_text()
    challenge = (PALOMAR / "Challenge.lean").read_text()
    solution = (PALOMAR / "Solution.lean").read_text()
    assert shared(defs) == shared(challenge), "Challenge definitions differ"
    public = headers(proof.replace("(_hε :", "(hε :"))
    assert public, "no public targets found"
    assert public == headers(challenge) == headers(solution), "target signatures differ"
    target_names = ["NonbinaryQDCChallenge." + name for name in public]
    comparator = json.loads((PALOMAR / "comparator.json").read_text())
    assert comparator["theorem_names"] == target_names, "Comparator inventory differs"
    mapping = json.loads((PALOMAR / "targets.json").read_text())
    assert [row["target"] for row in mapping] == list(public), "paper map differs"
    for name, text in [("Defs", defs), ("Main", proof), ("Solution", solution)]:
        assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", without_comments(text)), name
    imports = re.findall(r"^(?:public )?import (.+)$", challenge, re.M)
    assert imports == ["Mathlib"], "Challenge imports non-independent source"
    assert "import NonbinaryQDC.Challenge" not in solution
    challenge_holes = len(re.findall(r"\bsorry\b", without_comments(challenge)))
    assert challenge_holes == len(public), "unexpected Challenge holes"
    audit = (ROOT / "scripts/Audit.lean").read_text()
    for module in ["NonbinaryQDC.Defs", "NonbinaryQDC.Main", "NonbinaryQDC.Solution"]:
        assert "import all " + module in audit, "audit omits a proof module"
    for name in target_names:
        assert "`" + name in audit, "audit target inventory differs"
    print(json.dumps({
        "public_targets": len(public), "challenge_holes": challenge_holes,
        "proof_source_holes": 0, "shared_definitions": "identical",
        "target_signatures": "identical", "comparator_inventory": "complete",
        "verification": "target inventory, shared definitions and admission scan"
    }, indent=2))


if __name__ == "__main__":
    main()
