#!/usr/bin/env python3
"""Copy independent definitions and exact target signatures; never run Lean."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Maxima", "tropical_ultrametric", "U hU λ"),
    ("Maxima", "canonical_is_greatest_normalized", "U hC"),
    ("Maxima", "normalized_le_canonical", "U λ hC a b"),
    ("Maxima", "separation_maximum", "U hC hproper λ"),
    ("Maxima", "clade_iff_positive_separation", "u hC hproper"),
    ("Closure", "treeClosure_is_clade", "u hu C"),
    ("Closure", "treeClosure_minimal", "u hD hCD"),
    ("Closure", "hullClosure_extensive", "U C"),
    ("Closure", "hullClosure_mono", "U hU hCD"),
    ("Closure", "hullClosure_idempotent", "U hU C"),
    ("Closure", "realizable_iff_hullClosure", "U hU hC"),
    ("Closure", "clade_hull_characterization", "U hU hC"),
    ("Closure", "realizability_topology_invariant", "U V hU hV hUV hC"),
    ("Closure", "clade_in_hull_iff", "U hU hC"),
    ("Sharp", "universal_iff_coatoms", "U hU"),
    ("Sharp", "universal_card_lower", "U hU hcard h"),
    ("Sharp", "universal_formula", "C a b"),
    ("Sharp", "universal_family", "C"),
    ("Sharp", "disjoint_clade_obstruction", "hC hD hdisj"),
    ("Costs", "canonical_scan_bound", "(I := I) C"),
    ("Paths", "cycle_criterion", "E w"),
    ("Paths", "path_potential_bounds", "E w B hB hw v"),
    ("Paths", "integer_relaxation", "E w x ε hε hsmall hx"),
    ("Paths", "integer_strict_uniform", "E w x δ hδ hsmall hx"),
    ("Policies", "matrix_cycle_characterization", "A B δ"),
    ("Policies", "exact_matrix_optimum", "A B δ"),
    ("Policies", "matrix_optimum_attained", "A B"),
    ("Policies", "strict_iff_positive_optimum", "A B"),
    ("Joint", "tropical_height", "U λ hC"),
    ("Joint", "joint_margin_equivalence", "U Q λ δ"),
    ("Joint", "exact_joint_optimum", "U Q δ"),
    ("Joint", "joint_realizability", "U Q"),
    ("Mixed", "mixed_cycle_characterization", "A B strict"),
    ("Mixed", "coordinate_conditions_bridge", "U left right strict λ"),
    ("Strictness", "weak_integer_iff_strict", "A B ε hε hsmall"),
    ("Strictness", "strictness_epsilon_valid", "m q"),
    ("Strictness", "integer_shift_no_ties", "a b ε hε hε1"),
    ("Strictness", "strict_integer_iff_margin", "A B δ hδ hsmall"),
    ("Padding", "sparse_bounded_witness", "A B W hW hA hB x hx"),
    ("Padding", "padded_forces_span", "A B K M hM x hx"),
    ("Padding", "finite_padding_equivalence", "A B W M hW hA hB hrows hM"),
    ("Encoding", "block_ultrametric", "S A B H hH hS hSH hA hB"),
    ("Encoding", "block_no_equilateral", "S A B H hH hS hSH hA hB hne"),
    ("Encoding", "block_positive", "S A B hS hA hB"),
    ("Encoding", "comb_skeleton_no_equilateral", "n H"),
    ("Encoding", "encoded_margin", "S A B hS hB λ r"),
    ("Encoding", "encoded_joint_iff", "S A B hS hB"),
    ("Encoding", "encoded_topology_iff", "S A B hB λ"),
    ("Encoding", "integer_binary_encoding", "A B W hW hA hB ε hε hε1 hsmall"),
]


def generated():
    definitions = '\n\n'.join(re.sub(r'^import [^\n]+\n', '',
        (ROOT / f"CladeClosure/{module}.lean").read_text(), flags=re.M).strip()
        for module in ('Defs', 'JointDefs'))
    context = ("namespace CladeClosureChallenge\n\nopen CladeClosure\n\n"
               "variable {I X K R V : Type*} [Fintype I] [Nonempty I] [DecidableEq I]\n"
               "  [Fintype X] [DecidableEq X] [Fintype K] [Nonempty K]\n"
               "  [Fintype R] [Nonempty R] [DecidableEq R] [Fintype V]\n\n")
    challenge = "import Mathlib\n\n-- BEGIN SHARED DEFINITIONS\n" + definitions + "\n-- END SHARED DEFINITIONS\n\n" + context
    solution = "import CladeClosure\n\n" + context
    for module, name, arguments in TARGETS:
        source = (ROOT / f"CladeClosure/{module}.lean").read_text()
        match = re.search(r"^theorem " + re.escape(name) + r"\b[\s\S]*? := by\n", source, re.M)
        if match is None:
            raise RuntimeError(f"Cannot find {name}")
        signature = match.group(0).removesuffix(" := by\n")
        challenge += signature + " := by\n  sorry\n\n"
        solution += signature + f" := by\n  exact CladeClosure.{name} {arguments}\n\n"
    challenge += "end CladeClosureChallenge\n"
    solution += "end CladeClosureChallenge\n"
    config = {
        "challenge_module": "CladeClosure.Challenge",
        "solution_module": "CladeClosure.Solution",
        "theorem_names": ["CladeClosureChallenge." + name for _, name, _ in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = "import CladeClosure\n\n-- Run after a successful build; not executed for this draft.\n"
    audit += "\n".join("#print axioms CladeClosure." + name for _, name, _ in TARGETS) + "\n"
    return {"palomar/CladeClosure/Challenge.lean": challenge,
            "palomar/CladeClosure/Solution.lean": solution,
            "palomar/CladeClosure/comparator.json": json.dumps(config, indent=2) + "\n",
            "scripts/Audit.lean": audit}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, content in generated().items():
        dest = ROOT / path
        if args.check:
            if not dest.exists() or dest.read_text() != content:
                raise SystemExit(f"OUT OF SYNC: {path}")
        else:
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(content)
    print(f"{'CHECKED' if args.check else 'WROTE'}: independent definitions, {len(TARGETS)} target signatures, audit list")


if __name__ == "__main__":
    main()
