#!/usr/bin/env python3
"""Source-only integrity checks; this script does not compile or verify Lean proofs."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
PAL = ROOT / "palomar" / "CentroidSOCP"
BEGIN = "-- BEGIN SHARED DEFINITIONS\n"
END = "-- END SHARED DEFINITIONS\n"


def shared(text):
    assert text.count(BEGIN) == text.count(END) == 1
    return text[text.index(BEGIN):text.index(END) + len(END)]


def without_comments(text):
    result, i, depth = [], 0, 0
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
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            result.append(text[i])
            i += 1
    assert depth == 0, "Unclosed block comment"
    return "".join(result)


def declarations(text):
    text = without_comments(text)
    return {m[0]: " ".join(m[1].split()) for m in
            re.findall(r"\btheorem\s+(\w+)\b([\s\S]*?)\s*:=\s*by", text)}


def main():
    defs = (ROOT / "CentroidSOCP" / "Defs.lean").read_text()
    challenge = (PAL / "Challenge.lean").read_text()
    solution = (PAL / "Solution.lean").read_text()
    assert shared(defs) == shared(challenge), "Challenge definitions differ"
    assert re.findall(r"^import (.+)$", challenge, re.M) == ["Mathlib"]
    assert re.findall(r"^import (.+)$", solution, re.M) == ["CentroidSOCP.Main"]
    c, s = declarations(challenge), declarations(solution)
    assert c == s, "Challenge/Solution signatures differ"
    config = json.loads((PAL / "comparator.json").read_text())
    assert set(config["theorem_names"]) == {"CentroidSOCPChallenge." + n for n in c}
    assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    files = list((ROOT / "CentroidSOCP").glob("*.lean")) + [PAL / "Solution.lean"]
    for f in files:
        text = without_comments(f.read_text())
        assert not re.search(r"\b(sorry|admit)\b", text), f"Proof hole in {f}"
        assert not re.search(r"^\s*(axiom|unsafe|opaque)\b", text, re.M), f"Unsafe declaration in {f}"
        assert "CentroidSOCP.Challenge" not in text, f"Challenge import in {f}"
    assert len(re.findall(r"\bsorry\b", without_comments(challenge))) == len(c)
    library = "\n".join(f.read_text() for f in (ROOT / "CentroidSOCP").glob("*.lean"))
    for n in c:
        match = re.search(r"\btheorem\s+" + n + r"\b([\s\S]*?)\s*:=\s*by", library)
        assert match, n
        library_signature = " ".join(match.group(1).split())
        assert c[n].endswith(library_signature), f"Library signature differs for {n}"
    print(f"PASS: {len(c)} exact Challenge/Solution signatures, literal definitions, import isolation,")
    print(f"and no source holes or extra axiom declarations in {len(files)} proof files.")
    print("SOURCE CHECK ONLY: Lean compilation, kernel proof checking, and comparator were not run.")


if __name__ == "__main__":
    main()
