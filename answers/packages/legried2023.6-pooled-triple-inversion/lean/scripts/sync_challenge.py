#!/usr/bin/env python3
"""Check or regenerate statement-only Palomar wrappers sharing pure model definitions."""
import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "lean"
TARGETS = json.loads((ROOT / "checks/targets.json").read_text())


def theorem_type(module, name):
    source = (LEAN / "GDLPooled" / f"{module}.lean").read_text()
    short = name.rsplit(".", 1)[-1]
    start = source.index("theorem " + short) + len("theorem " + short)
    signature = source[start:source.index(":=", start)].strip()
    depth = 0
    for i, ch in enumerate(signature):
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth -= 1
        elif ch == ":" and depth == 0:
            binders, conclusion = signature[:i].strip(), signature[i+1:].strip()
            return f"∀ {binders},\n    {conclusion}" if binders else conclusion
    raise ValueError(f"Cannot locate the type of {module}.{name}")


def expected(solution):
    imported = "GDLPooled.BirthDeath" if solution else "GDLPooled.ModelDefs"
    text = ("module\n\npublic import " + imported + "\n\n"
            "@[expose] public section\n\n"
            "set_option linter.unusedVariables false\n\n"
            "open scoped ENNReal\nnamespace GDLPooledChallenge\n\nopen GDLPooled\n\n")
    for module, source, wrapper in TARGETS:
        proof = f"GDLPooled.{source}" if solution else "by\n  sorry"
        text += f"theorem {wrapper} : {theorem_type(module, source)} :=\n  {proof}\n\n"
    return text + "end GDLPooledChallenge\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = parser.parse_args()
    palomar = LEAN / "palomar/GDLPooled"
    for solution, name in [(False, "Challenge"), (True, "Solution")]:
        path = palomar / f"{name}.lean"
        wanted = expected(solution)
        if args.write:
            path.write_text(wanted)
        else:
            assert path.read_text() == wanted, f"Statement drift in {path}"
    config = json.loads((palomar / "comparator.json").read_text())
    assert config["theorem_names"] == ["GDLPooledChallenge." + t[2] for t in TARGETS]
    assert config["enable_nanoda"] is True
    for file in ["ModelDefs", "AlgebraDefs", "RateDefs"]:
        source = (LEAN / "GDLPooled" / f"{file}.lean").read_text()
        assert "\ntheorem " not in source and "\nlemma " not in source
        assert "sorry" not in source and "\naxiom " not in source
    assert (palomar / "Challenge.lean").read_text().count("sorry") == len(TARGETS)
    for path in list((LEAN / "GDLPooled").glob("*.lean")) + [palomar / "Solution.lean"]:
        assert "sorry" not in path.read_text(), f"Unexpected proof hole in {path}"
        assert "\naxiom " not in path.read_text(), f"Unexpected axiom in {path}"
    print(f"PASS: {len(TARGETS)} statements, shared model boundary, and no Solution/library holes")


if __name__ == "__main__":
    main()
