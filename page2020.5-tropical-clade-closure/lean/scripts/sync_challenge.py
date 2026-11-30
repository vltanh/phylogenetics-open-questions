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
]


def generated():
    definitions = (ROOT / "CladeClosure/Defs.lean").read_text()
    definitions = definitions.removeprefix("import Mathlib\n").strip()
    context = ("namespace CladeClosureChallenge\n\nopen CladeClosure\n\n"
               "variable {I X : Type*} [Fintype I] [Nonempty I] [Fintype X] [DecidableEq X]\n\n")
    challenge = "import Mathlib\n\n-- BEGIN SHARED DEFINITIONS\n" + definitions + "\n-- END SHARED DEFINITIONS\n\n" + context
    solution = "import CladeClosure.Costs\n\n" + context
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
    audit = "import CladeClosure.Costs\n\n-- Run after a successful build; not executed for this draft.\n"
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
