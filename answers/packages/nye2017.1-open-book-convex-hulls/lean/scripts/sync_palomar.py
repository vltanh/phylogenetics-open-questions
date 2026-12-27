#!/usr/bin/env python3
"""Generate or check independent Palomar definitions, targets, and proof replay.

Challenge and Solution each import only Mathlib. No theorem proved by the
library is imported into either environment. All target signatures are copied
from the library, as are all definitions. --check never rewrites files.
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MODULES = ["Defs", "OrthantDefs", "Hull", "Affine", "Projection", "Orthant"]
DEFINITION_MODULES = ["Defs", "OrthantDefs"]
TARGETS = [
    "cross_mix", "spine_slice_iff", "unoccupied_page_eq",
    "bookHull_eq_pageHull", "bookHull_polytope", "data_nonnegative",
    "data_spineSeeds_finite", "data_pageSeeds_finite",
    "finite_data_compact", "finite_data_closed", "recover_projection",
    "spine_affineSpan_eq", "page_affineSpan_iff", "page_affineSpan_product",
    "page_dimension_eq", "projection_certificate_sound", "global_certificate_sound",
    "reciprocal_boundary_update", "two_step_affine_formula",
    "affine_fixed_le_of_nonincrease", "two_step_crossing_dominates",
    "affine_return_between_seed", "affine_two_ray_extreme_domination",
    "affine_attained_certificate_sound", "affine_bellman_minimum",
    "affine_two_step_rank_descent", "affine_minimum_attained_rank",
    "affine_finite_stabilization", "affine_round_minimum_stable",
]


def body(name):
    text = (ROOT / "OpenBookHull" / f"{name}.lean").read_text()
    start = text.index("namespace OpenBookHull\n") + len("namespace OpenBookHull\n")
    end = text.rindex("end OpenBookHull")
    return text[start:end].strip() + "\n"


def outputs():
    bodies = {name: body(name) for name in MODULES}
    combined = "\n".join(bodies.values())
    statements = []
    for target in TARGETS:
        match = re.search(r"^theorem " + re.escape(target) + r"\b[\s\S]*? :=", combined, re.M)
        if not match:
            raise ValueError(f"No target signature: {target}")
        statements.append(match.group(0) + " by\n  sorry\n")
    preamble = "import Mathlib\n\nnoncomputable section\n\nnamespace OpenBookHullChallenge\n\n"
    postamble = "\nend OpenBookHullChallenge\nend\n"
    shared = "\n".join(bodies[name] for name in DEFINITION_MODULES)
    challenge = preamble + "-- BEGIN SHARED DEFINITIONS\n" + shared
    challenge += "-- END SHARED DEFINITIONS\n\n"
    for target, statement in zip(TARGETS, statements, strict=True):
        owner, = [name for name, body in bodies.items()
                  if re.search(r"^theorem " + re.escape(target) + r"\b", body, re.M)]
        variables = ""
        if owner in ("Hull", "Affine"):
            variables = "variable {d : ℕ} {K : Type*} {A : K → Set (Chart d)}"
        elif owner == "Projection":
            variables = "variable {d : ℕ}"
        elif owner == "Orthant":
            source = bodies[owner]
            context = "variable {V E I : Type*} (G : AffineNetwork V E I)"
            if source.index(context) < source.index("theorem " + target):
                variables = context
        challenge += "section\n" + variables + "\n\n" + statement + "\nend\n\n"
    challenge += postamble
    # Sections prevent module-level variable declarations accumulating in replay.
    solution = preamble + "-- BEGIN SHARED DEFINITIONS\n" + shared
    solution += "-- END SHARED DEFINITIONS\n\n"
    for name in [name for name in MODULES if name not in DEFINITION_MODULES]:
        solution += f"section Replay{name}\n\n{bodies[name]}\nend Replay{name}\n\n"
    solution += postamble
    comparator = {
        "challenge_module": "OpenBookHull.Challenge",
        "solution_module": "OpenBookHull.Solution",
        "theorem_names": [f"OpenBookHullChallenge.{name}" for name in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    out = ROOT / "palomar" / "OpenBookHull"
    return {
        out / "Challenge.lean": challenge,
        out / "Solution.lean": solution,
        out / "comparator.json": json.dumps(comparator, indent=2) + "\n",
    }


def main():
    check = "--check" in sys.argv[1:]
    if any(arg != "--check" for arg in sys.argv[1:]):
        raise SystemExit("usage: sync_palomar.py [--check]")
    failed = []
    for path, expected in outputs().items():
        if check:
            if not path.exists() or path.read_text() != expected:
                failed.append(str(path.relative_to(ROOT)))
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(expected)
    if failed:
        raise SystemExit("Stale generated files: " + ", ".join(failed))
    print(f"{'Checked' if check else 'Generated'} independent definitions and {len(TARGETS)} exact target signatures.")


if __name__ == "__main__":
    main()
