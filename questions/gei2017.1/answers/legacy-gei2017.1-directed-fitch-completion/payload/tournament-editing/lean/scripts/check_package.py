#!/usr/bin/env python3
"""Check independent statement headers and the theorem-free definition boundary.

This is a source check, not Lean elaboration or a Comparator/kernel check.
"""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = {
    "editCost_eq_literal": "T w c hT hw",
    "round_ordered": "T w c",
    "ordered_tournament": "c hc",
    "ordered_transitive": "c hc",
    "round_literal_le": "T w c hT hw",
    "ordered_cost_twice": "T w c hT hw hc",
    "all_budget_equivalence": "C hC T w hT hw budget",
    "fitch_edit_iff_ranking": "T w hT hw k",
    "cograph_edit_iff_ranking": "T w hT hw k",
    "optimum_doubles": "C hC T w hT hw opt hopt",
    "approximation_transfer": "T w c hT hw p q opt happrox",
    "approximation_lift": "T w c hT hw hc p q opt happrox",
    "marked_comb_explains": "n",
    "comb_leaf_count": "n",
}


def uncomment(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def declarations(text):
    return {m.group(1): " ".join(m.group(0).split()) for m in
            re.finditer(r"(?m)^theorem\s+(\w+)\b[\s\S]*?:= by", text)}


def check():
    main = (ROOT / "FitchEditing/Main.lean").read_text()
    defs = (ROOT / "FitchEditing/Defs.lean").read_text()
    challenge = (ROOT / "palomar/FitchEditing/Challenge.lean").read_text()
    solution = (ROOT / "palomar/FitchEditing/Solution.lean").read_text()
    config = json.loads((ROOT / "palomar/FitchEditing/comparator.json").read_text())
    assert not re.search(r"\b(theorem|lemma|axiom|opaque|sorry|admit)\b", uncomment(defs))
    for text in [main, solution]:
        assert not re.search(r"\b(sorry|admit|axiom)\b", uncomment(text))
    assert re.findall(r"(?m)^import (\S+)", challenge) == ["FitchEditing.Defs"]
    assert re.findall(r"(?m)^import (\S+)", solution) == ["FitchEditing.Main"]
    md, cd, sd = map(declarations, [main, challenge, solution])
    assert set(cd) == set(sd) == set(TARGETS)
    for name in TARGETS:
        assert md[name] == cd[name] == sd[name], name
    assert config["theorem_names"] == ["FitchEditingChallenge." + x for x in TARGETS]
    assert len(re.findall(r"\bsorry\b", uncomment(challenge))) == len(TARGETS)
    result = {"targets": len(TARGETS), "matching_headers": True,
              "challenge_imports_theorem_free_definitions_only": True,
              "proof_holes_outside_challenge": 0,
              "definitions_sha256": hashlib.sha256(defs.encode()).hexdigest(),
              "lean_compiled": False, "comparator_run": False}
    print(json.dumps(result, indent=2))
    return result


if __name__ == "__main__":
    check()
