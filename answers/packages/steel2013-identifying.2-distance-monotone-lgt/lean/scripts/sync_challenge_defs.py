#!/usr/bin/env python3
"""Regenerate or compare standalone Challenge, Solution, config, and axiom script.

Definitions are copied verbatim from Defs.lean. Target types are copied from the
proof modules, moving binders inside the type without changing their order or
implicitness. Solution uses the fully explicit source constant at exactly that
type. This is a text consistency check, not a Lean elaboration check.
"""
import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    "probability_decoding", "pect_literal_identity", "fork_literal_identity",
    "pect_cone_identities", "pect_step_cone", "pect_poisson_invariant",
    "pect_run_invariant", "pect_schedule_positive", "pect_limit_margin",
    "pect_limit_positive", "fork_step_safe", "fork_poisson_safe",
    "fork_run_safe", "fork_schedule_positive", "fork_limit_margin",
    "fork_limit_positive", "fork_run_invariant", "fork_early_positive",
    "fork_early_limit_positive", "equal_fork_closed_form",
    "fork_threshold_classification", "fork_ratio_sharp", "gap_realizable",
    "exponential_rate_ratio", "exponential_bias", "exponential_rate_order",
]


def target_types():
    found = {}
    for module in (ROOT / "DistanceLGT").glob("*.lean"):
        text = module.read_text()
        for match in re.finditer(r"(?ms)^theorem (\w+)\b(.*?)(?=^theorem |^end DistanceLGT|\Z)", text):
            name, tail = match.groups()
            if name not in TARGETS:
                continue
            head = tail.split(" := by", 1)[0]
            if head == tail:
                raise ValueError(f"Cannot find proof boundary: {name}")
            depth = 0
            for i, char in enumerate(head):
                if char in "({[":
                    depth += 1
                elif char in ")}]":
                    depth -= 1
                elif char == ":" and depth == 0:
                    binders, body = head[:i].strip(), head[i + 1:].strip()
                    found[name] = f"∀ {binders},\n    {body}" if binders else body
                    break
            else:
                raise ValueError(f"Cannot find type boundary: {name}")
    assert set(found) == set(TARGETS), set(TARGETS) - set(found)
    return found


def outputs():
    types = target_types()
    setup = "\nopen DistanceLGT Filter\nopen scoped Topology\n\nnamespace DistanceLGTChallenge\n\n"
    challenge = (
        "/- Standalone statements. Intentional proof holes occur only in this file. -/\n"
        + (ROOT / "DistanceLGT/Defs.lean").read_text() + setup
    )
    solution = "import DistanceLGT.Sharp\n" + setup
    for name in TARGETS:
        declaration = f"theorem {name} : {types[name]}"
        challenge += declaration + " := by\n  sorry\n\n"
        solution += declaration + f" := @DistanceLGT.{name}\n\n"
    challenge += "end DistanceLGTChallenge\n"
    solution += "end DistanceLGTChallenge\n"
    config = {
        "challenge_module": "DistanceLGT.Challenge",
        "solution_module": "DistanceLGT.Solution",
        "theorem_names": [f"DistanceLGTChallenge.{n}" for n in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = "import DistanceLGT.Solution\n\n/- Run only after successful elaboration. -/\n"
    audit += "\n".join(f"#print axioms DistanceLGTChallenge.{n}" for n in TARGETS) + "\n"
    return {
        ROOT / "palomar/DistanceLGT/Challenge.lean": challenge,
        ROOT / "palomar/DistanceLGT/Solution.lean": solution,
        ROOT / "palomar/DistanceLGT/comparator.json": json.dumps(config, indent=2) + "\n",
        ROOT / "scripts/Audit.lean": audit,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, expected in outputs().items():
        if args.check:
            assert path.read_text() == expected, f"Stale generated file: {path}"
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(expected)
    print(f"{len(TARGETS)} target types and shared definitions {'match' if args.check else 'written'}")


if __name__ == "__main__":
    main()
