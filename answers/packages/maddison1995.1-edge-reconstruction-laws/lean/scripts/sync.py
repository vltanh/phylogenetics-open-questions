#!/usr/bin/env python3
"""Synchronize independent Challenge/Solution without compiling Lean."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    "cap_pair_iff", "message_normalize", "normalized_edge_exact", "compute_correct",
    "repair_observations", "global_repair_bound", "global_minimizer_feasible",
    "hard_minimum_eq", "hard_pairs_eq", "table_correct", "edge_law_hard_exact",
    "marked_edge_law_exact",
]


def expected_files():
    defs = (ROOT / "EdgeLaws/Defs.lean").read_text()
    main = (ROOT / "EdgeLaws/Main.lean").read_text()
    target_dir = ROOT / "palomar/EdgeLaws"
    copied_defs = defs.replace("namespace EdgeLaws", "namespace EdgeLawsChallenge").replace(
        "end EdgeLaws", "end EdgeLawsChallenge")
    main_copy = main.replace("import EdgeLaws.Defs\n", "").replace(
        "namespace EdgeLaws", "namespace EdgeLawsChallenge").replace(
        "end EdgeLaws", "end EdgeLawsChallenge")
    challenge = copied_defs + "\nnamespace EdgeLawsChallenge\nnoncomputable section\n"
    for name in TARGETS:
        match = re.search(r"^theorem " + re.escape(name) + r"\b", main, re.M)
        assert match, name
        end = main.index(":= by", match.start())
        signature = main[match.start():end]
        challenge += "\nsection\n"
        if name in {"table_correct", "edge_law_hard_exact", "marked_edge_law_exact"}:
            challenge += "variable {I J S T U : Type*}\n"
        elif "{K :" not in signature:
            challenge += "variable {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]\n"
        challenge += signature + ":= by\n  sorry\nend\n"
    challenge += "\nend\nend EdgeLawsChallenge\n"
    solution = copied_defs + "\n" + main_copy
    audit = "import EdgeLaws.Main\n\n" + "\n".join(
        "#print axioms EdgeLaws." + name for name in TARGETS) + "\n"
    config = {
        "challenge_module": "EdgeLaws.Challenge",
        "solution_module": "EdgeLaws.Solution",
        "theorem_names": ["EdgeLawsChallenge." + name for name in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return {
        target_dir / "Challenge.lean": challenge,
        target_dir / "Solution.lean": solution,
        ROOT / "scripts/Audit.lean": audit,
        target_dir / "comparator.json": json.dumps(config, indent=2) + "\n",
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, expected in expected_files().items():
        if args.check:
            assert path.read_text() == expected, f"Out of sync: {path}"
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(expected)
    if args.check:
        for path in (ROOT / "EdgeLaws").glob("*.lean"):
            assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", path.read_text()), path
        solution = (ROOT / "palomar/EdgeLaws/Solution.lean").read_text()
        assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", solution)
        assert (ROOT / "palomar/EdgeLaws/Challenge.lean").read_text().count("  sorry\n") == len(TARGETS)
    print(f"{'Checked' if args.check else 'Wrote'} {len(TARGETS)} independent targets; no Lean invoked.")


if __name__ == "__main__":
    main()
