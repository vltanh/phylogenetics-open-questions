#!/usr/bin/env python3
"""Static source/statement checks; intentionally does not invoke Lean."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
PALOMAR = ROOT / "lean" / "palomar" / "TraceCut"


def declarations(path):
    content = path.read_text()
    return {m.group(1): " ".join(m.group(2).split())
            for m in re.finditer(r"^theorem\s+(\w+)(.*?)\s*:=\s*by", content, re.M | re.S)}


def without_comments(text):
    # These sources have nonnested block comments.
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def main():
    challenge = declarations(PALOMAR / "Challenge.lean")
    solution = declarations(PALOMAR / "Solution.lean")
    assert challenge == solution, "Challenge and Solution statements differ"
    cfg = json.loads((PALOMAR / "comparator.json").read_text())
    assert cfg["theorem_names"] == [f"TraceCutChallenge.{n}" for n in challenge]
    assert len(challenge) == 8
    for path in (ROOT / "lean").rglob("*.lean"):
        code = without_comments(path.read_text())
        if path.name == "Challenge.lean":
            assert len(re.findall(r"\bsorry\b", code)) == 8
        else:
            assert not re.search(r"\b(sorry|admit|axiom)\b", code), str(path)
    defs = without_comments((ROOT / "lean/TraceCut/Defs.lean").read_text())
    assert not re.search(r"^(theorem|lemma)\s", defs, re.M)
    imports = re.findall(r"^import\s+(\S+)", defs, re.M)
    assert imports == ["Mathlib"]
    assert (PALOMAR / "Challenge.lean").read_text().splitlines()[0] == "import TraceCut.Defs"
    print(json.dumps({"exact_matching_targets": len(challenge),
                      "proof_placeholders": "Challenge only",
                      "challenge_local_dependency": "theorem-free TraceCut.Defs",
                      "lean_compilation": "not run"}, indent=2))


if __name__ == "__main__":
    main()
