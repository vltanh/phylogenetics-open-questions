#!/usr/bin/env python3
"""Generate the Mathlib-only Challenge and Solution from the proof library."""
from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
NS = "MLRegions"
CHALLENGE_NS = "MLRegionsChallenge"
MODULES = ("Defs", "Gibbs", "Segment", "Connectivity", "FiniteGenerator")
TARGETS = (('Gibbs', 'self_score_max', 'Lemma 2.1'), ('Gibbs', 'self_score_strict', 'Lemma 2.1 strictness'), ('Segment', 'optimal_mix', 'Theorem 2.2'), ('Segment', 'optimal_mix_strict', 'Theorem 2.2 uniqueness'), ('Segment', 'approximate_gap', 'Proposition 2.3'), ('Connectivity', 'region_path_connected', 'Theorem 3.1'), ('Connectivity', 'parameterized_region_path_connected', 'Theorem 3.1 parameterization'), ('Connectivity', 'separated_region_path_connected', 'Theorem 3.2'), ('Connectivity', 'selected_region_path_connected', 'Theorem 3.3'), ('Connectivity', 'slide_continuous', 'Proposition 3.4 continuity'), ('Connectivity', 'slide_preserves_incidence', 'Proposition 3.4 preservation'), ('Connectivity', 'slide_endpoints', 'Proposition 3.4 endpoints'), ('Connectivity', 'slide_fixes_diagonal', 'Proposition 3.4 fixed diagonal'), ('Connectivity', 'saturated_region', 'Section 3 saturated-model identity'), ('FiniteGenerator', 'emitted_probability', 'Theorem 4.1 probability law'), ('FiniteGenerator', 'emitted_continuous', 'Theorem 4.1 continuity'), ('FiniteGenerator', 'productDomain_path_connected', 'Theorem 4.1 parameter domain'), ('FiniteGenerator', 'finite_generator_region', 'Theorem 4.1 connected region'), ('FiniteGenerator', 'restricted_generator_region', 'Theorem 4.1 parameter restriction')) + (('Connectivity', 'exclusive_region', 'Theorem 5.1'), ('Connectivity', 'priority_connected', 'Theorem 5.1'), ('Connectivity', 'cherry_rows', 'Theorem 6.1'), ('Connectivity', 'tree_valid', 'Theorem 6.1'), ('Connectivity', 'weak_connected', 'Theorem 6.1'), ('Connectivity', 'score_tangent', 'Theorem 6.1'), ('Connectivity', 'barrier_excluded', 'Theorem 6.1'), ('Connectivity', 'self_strict_AB', 'Theorem 6.1'), ('Connectivity', 'strict_disconnected', 'Theorem 6.1'), ('Connectivity', 'priority_by_contrasts', 'Theorem 5.1'), ('Connectivity', 'strict_half', 'Theorem 6.1'), ('Connectivity', 'split_strict', 'Theorem 6.1'), ('Connectivity', 'agreement_decreases', 'Lemma 5.2'), ('Connectivity', 'priority_paths', 'Theorem 5.1'), ('Connectivity', 'axis_rows', 'Theorem 6.2'), ('Connectivity', 'axis_valid', 'Theorem 6.2'), ('Connectivity', 'axis_bounds', 'Theorem 6.2'), ('Connectivity', 'axis_zero', 'Theorem 6.2'), ('Connectivity', 'axis_label', 'Theorem 6.2'), ('Connectivity', 'connected_forces_center', 'Theorem 6.2'), ('Connectivity', 'arbitrary_partition', 'Theorem 6.2'))


def renamed(text: str) -> str:
    text = re.sub(r"^import .*\n", "", text, flags=re.M)
    return text.replace(f"namespace {NS}\n", f"namespace {CHALLENGE_NS}\n").replace(
        f"end {NS}\n", f"end {CHALLENGE_NS}\n"
    ).lstrip("\n")


def declaration_header(text: str, name: str) -> str:
    name = name.rsplit(".", 1)[-1]
    match = re.search(rf"^theorem {re.escape(name)}\b", text, re.M)
    if not match:
        raise ValueError(f"theorem not found: {name}")
    end = text.index(":=", match.start())
    return text[match.start():end].rstrip()


def outputs() -> dict[Path, str]:
    source = {m: (ROOT / NS / f"{m}.lean").read_text() for m in MODULES}
    banner = "import Mathlib\n\n-- Source in MLRegions/.\n"
    challenge = banner + "-- The target declarations specify the required types.\n\n"
    solution = banner + "-- Self-contained proofs.\n\n"
    for module in MODULES:
        literal = renamed(source[module])
        statements = literal
        for mod, name, _ in TARGETS:
            if mod != module:
                continue
            short = name.rsplit(".", 1)[-1]
            start = re.search(rf"^theorem {re.escape(short)}\b", statements, re.M).start()
            body = statements.index(":=", start)
            following = re.search(
                r"^(omit |/--|/-!|(?:private )?(?:theorem |lemma |def |structure )|@\[|end(?: |$))",
                statements[body + 2:], re.M,
            )
            if following is None:
                raise ValueError(f"No declaration boundary after {name}")
            end = body + 2 + following.start()
            statements = statements[:body] + ":= by\n  sorry\n\n" + statements[end:]
        heading = f"/-! {NS}/{module}.lean -/\n"
        challenge += heading + statements + "\n"
        solution += heading + literal + "\n"
    challenge = challenge.rstrip() + "\n"
    solution = solution.rstrip() + "\n"
    comparator = {
        "challenge_module": f"{NS}.Challenge",
        "solution_module": f"{NS}.Solution",
        "theorem_names": [f"{CHALLENGE_NS}.{n}" for _, n, _ in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    target = ROOT / "palomar" / NS
    return {
        target / "Challenge.lean": challenge,
        target / "Solution.lean": solution,
        target / "comparator.json": json.dumps(comparator, indent=2) + "\n",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, expected in outputs().items():
        if args.check:
            if not path.exists() or path.read_text() != expected:
                raise SystemExit(f"Outdated: {path.relative_to(ROOT)}")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(expected)
    print(f"Palomar files {'match' if args.check else 'generated from'} the proof library, {len(TARGETS)} targets.")


if __name__ == "__main__":
    main()
