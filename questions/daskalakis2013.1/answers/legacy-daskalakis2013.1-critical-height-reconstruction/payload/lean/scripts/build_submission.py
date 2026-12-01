#!/usr/bin/env python3
"""Generate independent Challenge and matching wrappers; --check is read only."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Probability", "finite_chebyshev"),
    ("Probability", "finite_mixture_event_bound"),
    ("Intervals", "homology_sandwich"),
    ("Intervals", "homology_card_sandwich"),
    ("Intervals", "survival_deviation"),
    ("Intervals", "enlarged_intervals_disjoint"),
    ("Moments", "generator_first"),
    ("Moments", "generator_second"),
    ("Moments", "prefix_variance_bound"),
    ("Moments", "root_prefix_variance_bound"),
    ("Moments", "block_product_variance"),
    ("Moments", "centered_sum_moment"),
    ("Moments", "average_moment_bound"),
    ("Moments", "fourth_moment_recurrence"),
    ("Moments", "fourth_moment_bound"),
    ("Moments", "average_bias"),
    ("Main", "root_tail"),
    ("Main", "endpoint_tail"),
    ("Main", "survival_tail"),
    ("Main", "finite_reconstruction_certificate"),
    ("Budget", "four_term_budget"),
    ("Budget", "floor_radius"),
    ("Budget", "bias_budget"),
    ("Budget", "design_budget"),
    ("Distortion", "clip_error"),
    ("Distortion", "absolute_to_relative"),
    ("Distortion", "log_distance_distortion"),
    ("Tensor", "mean_map"),
    ("Tensor", "mean_tensor_product"),
    ("Tensor", "tensor_centered_cross_zero"),
    ("Tensor", "markov_pair_cross_moment"),
    ("BlockMoments", "independent_block_moments"),
    ("BlockMoments", "markov_block_moments"),
    ("RetainedMoments", "retained_estimator_moments"),
    ("RetainedMoments", "retained_observed_moments"),
    ("ModelCertificate", "projected_retained_moments"),
    ("DiscreteProbability", "discrete_chebyshev"),
    ("DiscreteProbability", "discrete_mixture_event_bound"),
    ("DiscreteMain", "discrete_root_tail"),
    ("DiscreteMain", "discrete_endpoint_tail"),
    ("DiscreteMain", "discrete_survival_tail"),
    ("DiscreteMain", "discrete_reconstruction_certificate"),
    ("ModelCertificate", "marked_reconstruction_certificate"),
]


def header(module, name):
    text = (ROOT / "CriticalHeight" / (module + ".lean")).read_text()
    start = text.index("theorem " + name)
    end = text.index(":=", start)
    return text[start:end].rstrip()


def arguments(head, name):
    """Read top-level explicit binders; implicit type and instance binders stay implicit."""
    rest = head[len("theorem " + name):]
    names = []
    i = 0
    while i < len(rest):
        if rest[i].isspace():
            i += 1
            continue
        if rest[i] == ":":
            break
        opener = rest[i]
        if opener not in "({[":
            raise ValueError((name, rest[i:i + 50]))
        stack = [opener]
        j = i + 1
        while stack:
            c = rest[j]
            if c in "({[":
                stack.append(c)
            elif c in ")}]":
                stack.pop()
            j += 1
        if opener == "(":
            names.extend(rest[i + 1:j - 1].split(":", 1)[0].split())
        i = j
    return names


def outputs():
    defs = (ROOT / "CriticalHeight/Defs.lean").read_text()
    # Statements themselves need Prop decisions and finite dependent-Pi instances.
    defs = defs.replace("noncomputable section\n", "noncomputable section\nopen scoped Classical\n", 1)
    defs = defs.replace("namespace CriticalHeight", "namespace CriticalHeightChallenge")
    defs = defs.rsplit("end CriticalHeight", 1)[0]
    for module in ["TensorDefs", "DiscreteDefs"]:
        text = (ROOT / "CriticalHeight" / (module + ".lean")).read_text()
        body = text.split("namespace CriticalHeight\n", 1)[1].rsplit("end CriticalHeight", 1)[0]
        defs += "\n" + body
    challenge = defs + "\n/- Independent problem statements: intentional obligations only below. -/\n\n"
    solution = defs.replace("import Mathlib", "import CriticalHeight.Budget\nimport CriticalHeight.Distortion\nimport CriticalHeight.ModelCertificate")
    solution += "\n/- Matching statements proved from the supplied library. -/\n\n"
    for module, name in TARGETS:
        h = header(module, name)
        challenge += h + " := by\n  sorry\n\n"
        args = " ".join(arguments(h, name))
        solution += h + " := by\n  exact CriticalHeight." + name + " " + args + "\n\n"
    challenge += "end CriticalHeightChallenge\n"
    solution += "end CriticalHeightChallenge\n"
    config = {
        "challenge_module": "CriticalHeight.Challenge",
        "solution_module": "CriticalHeight.Solution",
        "theorem_names": ["CriticalHeightChallenge." + n for _, n in TARGETS],
        # All model definitions have fixed bodies; none is a definition hole.
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    # clipUnit is used by the Challenge but resides in its own production module.
    clipping = "def clipUnit (x : ℝ) : ℝ := min 1 (max 0 x)\n\n"
    challenge = challenge.replace("/- Independent problem statements", clipping + "/- Independent problem statements")
    solution = solution.replace("/- Matching statements", clipping + "/- Matching statements")
    audit = "import CriticalHeight.Budget\nimport CriticalHeight.Distortion\nimport CriticalHeight.ModelCertificate\n\n"
    audit += "-- This audit entry point has not been run in this research draft.\n"
    audit += "\n".join("#print axioms CriticalHeight." + n for _, n in TARGETS) + "\n"
    return {
        ROOT / "palomar/CriticalHeight/Challenge.lean": challenge,
        ROOT / "palomar/CriticalHeight/Solution.lean": solution,
        ROOT / "palomar/CriticalHeight/comparator.json": json.dumps(config, indent=2) + "\n",
        ROOT / "scripts/Audit.lean": audit,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, expected in outputs().items():
        if args.check:
            assert path.read_text() == expected, path
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(expected)
    for path in (ROOT / "CriticalHeight").glob("*.lean"):
        clean = re.sub(r"/-.*?-/|--[^\n]*", "", path.read_text(), flags=re.S)
        assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", clean), path
    print(f"{len(TARGETS)} independent signatures and definition copies match; production admission scan passes.")
    print("Lean compilation, kernel checking, Comparator and executable axiom auditing were not run.")


if __name__ == "__main__":
    main()
