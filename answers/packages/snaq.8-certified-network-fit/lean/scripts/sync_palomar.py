#!/usr/bin/env python3
"""Generate matching Challenge and Solution theorem statements from the proof modules."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = {
    "evidence_nonneg": "Proposition 2.1: nonnegative marginal evidence",
    "evidence_mean": "Proposition 2.1: exact mean under arbitrary quartet dependence",
    "finite_markov": "Proposition 2.1: finite type-I bound",
    "profile_lower": "Theorem 2.2: exact profile is a lower certificate",
    "profile_valid": "Theorem 2.2: composite-null type-I control",
    "certificate_valid": "Theorem 2.2: certified lower bounds suffice",
    "profile_antitone": "Theorems 2.2 and Proposition 4.1: nested nulls",
    "fitted_point_upper": "Theorem 2.2: fitted-point inequality has the wrong direction for rejection",
    "training_valid": "Proposition 2.3: independent-training averaging",
    "predictive_positive": "Proposition 3.1: positive predictive probabilities",
    "predictive_normalized": "Proposition 3.1: normalized predictive probabilities",
    "polya_positive": "Proposition 3.1: positive word mass",
    "polya_normalized": "Proposition 3.1: normalized word mass",
    "polya_closed": "Proposition 3.1: factorial count identity",
    "universal_mass": "Proposition 3.1: uniform-Dirichlet word mass from zero counts",
    "iid_count_likelihood": "Proposition 3.1: iid likelihood from counts",
    "iid_projection": "Proposition 3.1: projection of independent whole loci",
    "rayFit_bounds": "Theorem 3.2: maximizing parameter is feasible",
    "ray_maximum": "Theorem 3.2: exact tree-ray likelihood maximum",
    "rayEnvelope_positive": "Theorem 3.2: positive likelihood envelope",
    "tree_ray_envelope": "Theorem 3.2: all three quartet rays",
    "envelope_certificate": "Theorem 3.3: rowwise envelopes give valid lower evidence",
    "lower_le_profile": "Theorem 3.3: certificate lies below exact profile",
    "cycle_formula": "Theorem 3.4: published two-tree mixture equals the contrast chart",
    "cycle_image": "Theorem 3.4: complete positive four-cycle stochastic image",
    "cycle_fibre": "Theorem 3.4: complete inheritance fibre and finite parameter recovery",
    "cycle_fit_feasible": "Theorem 3.5: each pooling branch is feasible in the closed wedge",
    "cycle_fit_maximum": "Theorem 3.5: global likelihood maximum for every count triple",
    "cycleEnvelope_positive": "Theorem 3.5: positive continuous-model likelihood envelope",
    "cycle_supremum": "Theorem 3.5: exact supremum over all finite positive cycle parameters",
    "cycle_order_union": "Proposition 3.6: freely varying cycle order saturates the quartet simplex",
    "nested_size_valid": "Proposition 4.1: model-size lower confidence bound",
    "product_invalid": "Proposition 4.2: dependent product counterexample",
    "relaxation_gap": "Proposition 4.2: unbounded row-relaxation gap",
    "saturated_no_power": "Proposition 4.2: exact no-power certificate",
    "mixture_dominated": "Proposition 4.2: finite-mixture envelope bound",
    "grid_rows": "lem:gridrows, One grid point per topology retains the quantitative lower bound on all word probabilities",
    "grid_minimum": "thm:grid, For a finite network family and finite coordinates the grid minimum is attained",
    "grid_certificate": "thm:grid, Discounting the fitted grid score gives a lower certificate against the entire continuous family",
    "grid_bracket": "thm:grid, The discounted and ordinary grid minima bracket the continuous profile",
    "grid_validity": "thm:grid, The lower bound controls type I error for any choice of precision based on the fixed data",
    "grid_convergence": "thm:converge, Both grid endpoints tend to the full profile for each fixed observation",
}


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
    headers = {}
    for path in sorted((ROOT / "NetworkFit").glob("*.lean")):
        text = path.read_text()
        for name, header in re.findall(r"theorem\s+(\w+)\s*([\s\S]*?)\s*:=\s*by", text):
            if name in TARGETS:
                headers[name] = f"theorem {name} {header}"
    if set(headers) != set(TARGETS):
        raise AssertionError(f"Missing target headers: {set(TARGETS)-set(headers)}")
    common = "\nnamespace NetworkFitChallenge\n\nopen NetworkFit WholeGeneML\nopen scoped BigOperators\n\n"
    challenge = "module\n\npublic import NetworkFit.GridDefs\n\npublic section\n"+common
    solution = "module\n\npublic import NetworkFit.Main\n\npublic section\n"+common
    for name, label in TARGETS.items():
        header = headers[name]
        args = " ".join(explicit_arguments(header[len('theorem ')+len(name):]))
        challenge += f"/-- {label}. -/\n{header} := by\n  sorry\n\n"
        solution += f"/-- {label}. -/\n{header} := by\n  exact NetworkFit.{name} {args}\n\n"
    challenge += "end NetworkFitChallenge\n"
    solution += "end NetworkFitChallenge\n"
    comparator = {
        "challenge_module": "NetworkFit.Challenge",
        "solution_module": "NetworkFit.Solution",
        "theorem_names": ["NetworkFitChallenge." + x for x in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return {
        ROOT / "palomar/NetworkFit/Challenge.lean": challenge,
        ROOT / "palomar/NetworkFit/Solution.lean": solution,
        ROOT / "palomar/NetworkFit/comparator.json": json.dumps(comparator, indent=2) + "\n",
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
