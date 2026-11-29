#!/usr/bin/env python3
"""Check source fidelity and packaging. This does not compile or kernel-check Lean."""
from pathlib import Path
import json
import re

LEAN = Path(__file__).resolve().parents[1]
LIB = LEAN / "MedianObstruction"
PAL = LEAN / "palomar/MedianObstruction"


def clean(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def statement(text, name):
    match = re.search(r"^theorem " + re.escape(name) + r"\b", text, re.M)
    assert match, f"Missing declaration {name}"
    end = text.index(":= by", match.start())
    return re.sub(r"\s+", " ", text[match.start():end]).strip()


def main():
    targets = json.loads((LEAN / "scripts/targets.json").read_text())
    challenge = (PAL / "Challenge.lean").read_text()
    solution = (PAL / "Solution.lean").read_text()
    defs = (LIB / "Defs.lean").read_text()
    defs = defs[defs.index("namespace MedianObstruction"):].strip()
    copied = challenge.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split(
        "\n-- END SHARED DEFINITIONS", 1)[0].strip()
    assert defs == copied, "Challenge definitions differ from the library"
    assert re.findall(r"^import (.+)$", challenge, re.M) == ["Mathlib"]
    assert "Challenge" not in "\n".join(re.findall(r"^import (.+)$", solution, re.M))
    for path in [*LIB.glob("*.lean"), PAL / "Solution.lean"]:
        code = clean(path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", code), path
    assert len(re.findall(r"\bsorry\b", clean(challenge))) == len(targets)
    for target in targets:
        name = target["name"]
        library = (LIB / (target["module"] + ".lean")).read_text()
        assert statement(library, name) == statement(challenge, name) == statement(solution, name), name
    config = json.loads((PAL / "comparator.json").read_text())
    assert config["theorem_names"] == ["MedianObstructionChallenge." + t["name"] for t in targets]
    assert set(config["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}
    assert (LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    assert next(p for p in manifest["packages"] if p["name"] == "mathlib")["inputRev"] == "v4.37.0-rc1"
    for required in ("formalization.yaml", "Challenge.lean", "Solution.lean", "comparator.json"):
        assert (PAL / required).is_file()
    print(f"PASS: {len(targets)} identical library/Challenge/Solution statements; independent definitions;")
    print("      no proof holes or extra axioms in library/Solution; pinned dependencies and comparator targets.")
    print("STATUS: source-level audit only; Lean compilation and kernel/comparator execution NOT performed.")


if __name__ == "__main__":
    main()
