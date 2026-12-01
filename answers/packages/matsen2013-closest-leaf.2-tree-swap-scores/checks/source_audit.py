#!/usr/bin/env python3
"""Static package checks. This is not Lean elaboration or kernel verification."""

from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PAL = LEAN / "palomar" / "TreeSwap"


def without_comments(text):
    """Remove nested Lean block comments and line comments for a token scan."""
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
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    assert depth == 0, "unclosed block comment"
    return "".join(out)


def shared(text):
    first, last = "-- BEGIN SHARED DEFINITIONS", "-- END SHARED DEFINITIONS"
    assert text.count(first) == text.count(last) == 1
    return text[text.index(first):text.index(last) + len(last)]


def signatures(text):
    found = {}
    for match in re.finditer(r"(?m)^theorem (\w+)\b([\s\S]*?)\s:=", text):
        name = match.group(1)
        assert name not in found, f"duplicate declaration: {name}"
        found[name] = " ".join(match.group(0)[:-3].split())
    return found


def main():
    definitions = (LEAN / "TreeSwap" / "Defs.lean").read_text()
    challenge = (PAL / "Challenge.lean").read_text()
    solution = (PAL / "Solution.lean").read_text()
    library_files = sorted((LEAN / "TreeSwap").glob("*.lean"))
    library = "\n".join(p.read_text() for p in library_files)
    config = json.loads((PAL / "comparator.json").read_text())
    assert shared(definitions) == shared(challenge), "definition copy mismatch"
    assert re.findall(r"(?m)^public import (.+)$", challenge) == ["Mathlib"]
    assert "import TreeSwap.Challenge" not in solution
    targets = [n.removeprefix("TreeSwapChallenge.") for n in config["theorem_names"]]
    assert len(targets) == len(set(targets)) == 11
    libs, chals, sols = map(signatures, [library, challenge, solution])
    assert set(chals) == set(sols) == set(targets)
    for target in targets:
        assert libs[target] == chals[target] == sols[target], target
    proof_text = without_comments(library + "\n" + solution)
    forbidden = re.findall(r"\b(sorry|admit|axiom|unsafe|sorryAx)\b", proof_text)
    assert not forbidden, forbidden
    assert len(re.findall(r"\bsorry\b", without_comments(challenge))) == 11
    assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    assert config["enable_nanoda"] is True
    audit = (LEAN / "scripts" / "Audit.lean").read_text()
    actual_imports = set(re.findall(r"(?m)^import all (\S+)", audit))
    expected_imports = {"TreeSwap." + p.stem for p in library_files} | {"TreeSwap.Solution"}
    assert actual_imports == expected_imports
    for target in targets:
        assert "``TreeSwap." + target in audit
        assert "``TreeSwapChallenge." + target in audit
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    print(json.dumps({
        "target_signatures_match": len(targets),
        "shared_definition_copy": "identical",
        "proof_source_placeholders": 0,
        "challenge_placeholders": 11,
        "audit_imports_match": len(actual_imports),
        "lean_compiled": False,
        "axiom_audit_executed": False,
        "comparator_executed": False,
        "nanoda_executed": False,
    }, indent=2))


if __name__ == "__main__":
    main()
