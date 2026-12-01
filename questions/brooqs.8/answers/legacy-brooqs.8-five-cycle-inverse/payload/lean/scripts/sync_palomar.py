#!/usr/bin/env python3
"""Generate or check independent definitions and literally identical target headers."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = {'quartet_normalization': 'Proposition 1: five normalized quartet rows', 'population_chart': 'Proposition 1: literal CF aggregation equals the contrast chart', 'positive_contrasts': 'Proposition 1: four strictly positive contrasts', 'unique_zero': 'Propositions 1 and Theorem 5: unique zero and hybrid position', 'chart_row': 'Proposition 2: row normalization', 'chart_contrasts': 'Proposition 2: extraction from the linear chart', 'linear_inverse': 'Proposition 2: exact recovery of every matrix entry', 'sums': 'Theorem 3: two compressed sum identities', 'factorization': 'Theorem 3: factored quadratic equation', 'mixed_bounds': 'Theorem 3: stochastic mixed outer edge', 'positive_root_unique': 'Theorems 3 and 4: uniqueness of a positive root', 'root_spec': 'Theorems 3 and 4: explicit radical root in the open unit interval', 'recover_forward': 'Theorem 3: complete parameter recovery', 'population_injective': 'Theorem 3: global injectivity of the compressed stochastic map', 'balance': 'Theorem 4: complementary inheritance masses', 'pair_inverse': 'Theorem 4: positive edge recovery and both contrast identities', 'inverse_certificate': 'Theorem 4: constructive stochastic sufficiency', 'image_test_certificate': 'Theorem 4: radical membership test implies the inverse certificate', 'forward_image_test': 'Theorem 4: necessity of all image tests', 'image_iff': 'Theorem 4: complete stochastic-image equivalence', 'orders_complete': 'Theorem 5: exhaustive twelve circular-order representatives', 'unique_order': 'Theorem 5: strict negative certificate for every incorrect order', 'collapsed_stability': 'Theorem 6: global one-half Lipschitz bound for the two collapsed parameters', 'rotated_zero': 'Theorem 5: every rotation identifies the same hybrid component', 'parental_reversal': 'Theorem 5: reversal exchanges parents and outer edges'}


def explicit_arguments(header):
    args = []
    depth = 0
    start = None
    bracket = None
    for i, char in enumerate(header):
        if depth == 0 and char in "({[":
            depth, start, bracket = 1, i + 1, char
        elif depth:
            if char in "({[":
                depth += 1
            elif char in ")}]":
                depth -= 1
                if depth == 0 and bracket == "(":
                    body = header[start:i]
                    args.extend(body.split(":", 1)[0].strip().split())
        elif char == ":":
            break
    return args


def generated():
    defs = (ROOT / "FiveCycle/Defs.lean").read_text()
    shared = defs.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split("-- END SHARED DEFINITIONS", 1)[0]
    headers = {}
    for path in sorted((ROOT / "FiveCycle").glob("*.lean")):
        text = path.read_text()
        for name, header in re.findall(r"theorem\s+(\w+)\s*([\s\S]*?)\s*:=\s*by", text):
            if name in TARGETS:
                headers[name] = f"theorem {name} {header}"
    if set(headers) != set(TARGETS):
        raise AssertionError(f"Missing target headers: {set(TARGETS)-set(headers)}")
    common = "\nnamespace FiveCycleChallenge\n\nopen FiveCycle\nopen scoped BigOperators\n\n"
    challenge = "import Mathlib\n\n-- Independent definitions: no project proof import.\n" + shared + common
    solution = "import FiveCycle.Main\n" + common
    audit = "import FiveCycle.Main\n\n"
    for name, label in TARGETS.items():
        header = headers[name]
        args = " ".join(explicit_arguments(header[len('theorem ')+len(name):]))
        challenge += f"/-- {label}. -/\n{header} := by\n  sorry\n\n"
        solution += f"/-- {label}. -/\n{header} := by\n  exact FiveCycle.{name} {args}\n\n"
        audit += f"#print axioms FiveCycle.{name}\n"
    challenge += "end FiveCycleChallenge\n"
    solution += "end FiveCycleChallenge\n"
    comparator = {
        "challenge_module": "FiveCycle.Challenge",
        "solution_module": "FiveCycle.Solution",
        "theorem_names": ["FiveCycleChallenge." + x for x in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return {
        ROOT / "palomar/FiveCycle/Challenge.lean": challenge,
        ROOT / "palomar/FiveCycle/Solution.lean": solution,
        ROOT / "palomar/FiveCycle/comparator.json": json.dumps(comparator, indent=2) + "\n",
        ROOT / "scripts/Audit.lean": audit,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, content in generated().items():
        if args.check:
            if not path.exists() or path.read_text() != content:
                raise AssertionError(f"Out of sync: {path}")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
    print(f"PASS: {len(TARGETS)} literal Challenge/Solution targets and shared definitions.")


if __name__ == "__main__":
    main()
