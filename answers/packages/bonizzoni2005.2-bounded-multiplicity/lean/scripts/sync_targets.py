#!/usr/bin/env python3
"""Generate or statically check exact standalone Challenge/Solution targets.

This script never invokes Lean. Agreement is a source-level check only.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
BEGIN = "-- BEGIN SHARED DEFINITIONS\n"
END = "-- END SHARED DEFINITIONS\n"
TARGETS = [
    ("LCA", "rootImage_greatest_prefix", "loc g p"),
    ("LCA", "shared_label_forces_duplication", "loc l r a hl hr"),
    ("Composition", "composition_cost", "b h loc"),
    ("Composition", "common_label_cost", "b a h loc"),
    ("Composition", "flatten_leafCount", "b"),
    ("Composition", "flatten_copies", "b a"),
    ("Composition", "multiplicity_bound", "b h a"),
    ("Composition", "five_tree_transfer", "b a ha hu hf loc"),
    ("Reduction", "threshold_equivalence", "b h D k"),
    ("Reduction", "minimizers_equivalence", "b h D loc"),
    ("Reduction", "minimum_value_equivalence", "b h D k"),
    ("Reduction", "excess_cost_preserved", "b h loc k"),
    ("Reduction", "offset_optimum_bound", "k c hk"),
    ("Reduction", "approximation_transfer", "b h loc k hk ε hε ha"),
    ("Reduction", "five_tree_decision", "b a ha hu hf D k"),
    ("Unique", "ownLoc_is_leafPath", "t h a ha"),
    ("Unique", "unique_self_cost_zero", "t h"),
    ("Unique", "unique_minimum_zero", "t h"),
    ("Expansion", "expansion_injective", "e"),
    ("Expansion", "expansion_lcp", "e p q"),
    ("Expansion", "cost_expansion", "e loc g"),
    ("Expansion", "cost_expansions", "es loc g"),
    ("Apparent", "unique_apparent_zero", "t h"),
    ("Apparent", "composition_apparent", "b h"),
    ("Apparent", "five_tree_apparent", "b a ha hu hf"),
]


def header(source, name):
    m = re.search(r"\btheorem\s+" + re.escape(name) + r"\b[\s\S]*?\s*:=", source)
    if not m:
        raise AssertionError(f"missing theorem {name}")
    return re.sub(r"(?<![.\w])Tree\b", "BoundedDup.Tree", m.group(0)[:-2].rstrip())


def products():
    definitions = (ROOT / "BoundedDup/Defs.lean").read_text()
    block = definitions[definitions.index(BEGIN):definitions.index(END) + len(END)]
    challenge = "import Mathlib\n\n" + block + "\nopen BoundedDup\n\nnamespace BoundedDupChallenge\n\n"
    solution = "import BoundedDup.Main\n\nopen BoundedDup\n\nnamespace BoundedDupChallenge\n\n"
    inventory = []
    for module, name, args in TARGETS:
        h = header((ROOT / f"BoundedDup/{module}.lean").read_text(), name)
        challenge += h + " := by\n  sorry\n\n"
        solution += h + f" := by\n  exact BoundedDup.{name} {args}\n\n"
        inventory.append({"module": f"BoundedDup.{module}", "name": name, "header": h})
    challenge += "end BoundedDupChallenge\n"
    solution += "end BoundedDupChallenge\n"
    config = {
        "challenge_module": "BoundedDup.Challenge",
        "solution_module": "BoundedDup.Solution",
        "theorem_names": ["BoundedDupChallenge." + name for _, name, _ in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "enable_nanoda": True,
    }
    audit = "import BoundedDup.Main\nimport BoundedDup.Solution\n\n"
    for source in sorted((ROOT / "BoundedDup").glob("*.lean")):
        for name in re.findall(r"\btheorem\s+(\w+)", source.read_text()):
            audit += f"#print axioms BoundedDup.{name}\n"
    audit += "\n"
    for _, name, _ in TARGETS:
        audit += f"#print axioms BoundedDupChallenge.{name}\n"
    return {
        "palomar/BoundedDup/Challenge.lean": challenge,
        "palomar/BoundedDup/Solution.lean": solution,
        "palomar/BoundedDup/comparator.json": json.dumps(config, indent=2) + "\n",
        "scripts/targets.json": json.dumps(inventory, indent=2, ensure_ascii=False) + "\n",
        "scripts/Audit.lean": audit,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for name, content in products().items():
        p = ROOT / name
        if args.check:
            assert p.read_text() == content, f"stale generated file {name}"
        else:
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(content)
    print(f"{len(TARGETS)} source-exact targets; shared definitions synchronized")


if __name__ == "__main__":
    main()
