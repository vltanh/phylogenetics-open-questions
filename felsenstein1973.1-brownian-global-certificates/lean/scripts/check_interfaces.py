#!/usr/bin/env python3
"""Static interface checks only. This does not invoke Lean or establish elaboration."""
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
PAL = ROOT / "palomar/BrownianCertificates"


def strip_comments(text):
    # These project sources use no nested block comments or comment delimiters in strings.
    text = re.sub(r"/-[\s\S]*?-/", "", text)
    return re.sub(r"--[^\n]*", "", text)


def signatures(text):
    return {name: re.sub(r"\s+", " ", body).strip()
            for name, body in re.findall(r"(?m)^theorem\s+(\w+)\b([\s\S]*?)\s:=", strip_comments(text))}


def shared(text):
    begin, end = "-- BEGIN SHARED DEFINITIONS\n", "-- END SHARED DEFINITIONS\n"
    assert text.count(begin) == text.count(end) == 1
    return text[text.index(begin):text.index(end) + len(end)]


def main():
    config = json.loads((PAL / "comparator.json").read_text())
    challenge = (PAL / "Challenge.lean").read_text()
    solution = (PAL / "Solution.lean").read_text()
    library_paths = sorted((ROOT / "BrownianCertificates").glob("*.lean"))
    library = "\n".join(p.read_text() for p in library_paths)
    cs, ss, ls = signatures(challenge), signatures(solution), signatures(library)
    names = [x.removeprefix("BrownianCertificatesChallenge.") for x in config["theorem_names"]]
    assert len(names) == len(set(names)) == 20
    assert set(cs) == set(ss) == set(names)
    for name in names:
        assert cs[name] == ss[name] == ls[name], f"signature mismatch: {name}"
    assert shared(challenge) == shared((ROOT / "BrownianCertificates/Defs.lean").read_text())
    imports = re.findall(r"(?m)^import\s+(\S+)", challenge)
    assert imports == ["Mathlib"], imports
    proof_source = strip_comments(library + solution)
    assert not re.search(r"\b(sorry|admit|sorryAx)\b", proof_source)
    assert not re.search(r"(?m)^\s*(axiom|opaque)\b", proof_source)
    assert len(re.findall(r"\bsorry\b", strip_comments(challenge))) == len(names)
    assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    assert config["enable_nanoda"] is True
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    mathlib = next(x for x in manifest["packages"] if x["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    print(json.dumps({"targets":len(names), "signatures_match":"Challenge, Solution, library",
                     "definitions_match":True, "proof_source_admissions":0,
                     "challenge_target_admissions":len(names), "lean_compiled":False}, indent=2))


if __name__ == "__main__":
    main()
