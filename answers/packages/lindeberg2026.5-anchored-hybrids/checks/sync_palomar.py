"""Synchronize independent statement signatures, proof wrappers and audit targets."""

import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1] / "lean"
LIB = "AnchoredHybrids"
PAL = ROOT / "palomar" / LIB
NS = "AnchoredHybridsDraft"
GROUPS = [
    ("""variable {I X V : Type*} [Fintype I] [Fintype X] [Fintype V]
  [DecidableEq I] [PartialOrder I] [DecidableLE I] [DecidableEq V]""", {
        "anchored_constraints_force_signatures": "m g row leaf h",
        "mixed_signature_has_hybrid": "m g row leaf h s hs",
        "anchored_global_lower": "m g row leaf h",
        "ancestor_forest_optimum": "m hf hu hne",
        "antichain_block_lower": "m ha g row leaf h hr",
        "antichain_simultaneous_optimum": "m ha hne",
        "dag_block_lower": "m ha g row leaf h",
        "completion_lower": "A ha g leaf h",
        "completion_upper": "A ha m hc hne",
        "conflict_criterion": "A ha hne network perBlock k",
        "completion_iff": "A ha hne globalLimit blockLimit network",
    }),
    ("""variable {I X V : Type*} [Fintype I] [DecidableEq I]
  [PartialOrder I] [DecidableLE I] [DecidableEq V]""", {
        "listed_acyclic": "m p",
        "listed_iff": "m g leaf",
    }),
    ("variable {I X : Type*}", {
        "partial_acyclic": "A p",
    }),
    ("variable {X : Type*} [Fintype X] [DecidableEq X]", {
        "color_cost": "E m hc",
        "color_completion": "E k",
    }),
    ("variable {X : Type*} [Fintype X]", {
        "color_witness": "E k f hf",
        "coloring_reduction": "E k network perBlock tuple",
    }),
    ("variable {V : Type*} [DecidableEq V]", {
        "level_by_pairs": "g",
    }),
    ("""variable {Y V : Type*} [Fintype Y] [DecidableEq V] [Fintype V]""", {
        "small_model": "R S g leaf hg",
        "budget_certificate": "R S network perBlock k",
    }),
]
FILES = sorted((ROOT / LIB).glob("*.lean"))
TARGETS = [name for _, block in GROUPS for name in block]
CONFIG = {
    "challenge_module": LIB + ".Challenge",
    "solution_module": LIB + ".Solution",
    "theorem_names": [NS + "." + name for name in TARGETS],
    "definition_names": [],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    "enable_nanoda": True,
}


def signatures():
    found = {}
    for path in FILES:
        text = path.read_text()
        assert not re.search(r"\b(sorry|admit|native_decide|axiom)\b", text), path
        if path.stem == "Model" or path.stem.endswith("Defs"):
            assert not re.search(r"^(?:theorem|lemma)\s", text, re.M), path
            for dep in re.findall(r"^(?:public )?import (\S+)", text, re.M):
                assert dep in ("Mathlib", LIB + ".Model") or dep.endswith("Defs"), path
        for match in re.finditer(r"^theorem (\w+)[\s\S]*? := by\n", text, re.M):
            name = match[1]
            assert name not in found and match[0].count("theorem ") == 1, name
            found[name] = match[0]
    assert set(found) == set(TARGETS) | {"common_block", "local_block_lower", "small_core"}
    return found


def wrapper(headers, challenge):
    imports = ["ConflictDefs"] if challenge else ["Listed", "Reduction", "Peer", "Certificate", "Conflict"]
    deps = "\n".join("public import " + LIB + "." + dep for dep in imports)
    out = f"""module

{deps}

set_option autoImplicit false

@[expose] public section

namespace {NS}

open Finset Relation

"""
    for variables, block in GROUPS:
        out += "section\n" + variables + "\n\n"
        for name, args in block.items():
            header = headers[name]
            if name == "anchored_constraints_force_signatures":
                header = header.replace("\n", "\n    " + variables.removeprefix("variable ") + "\n", 1)
            proof = "sorry" if challenge else f"exact Proof.{name} {args}"
            out += header + "  " + proof + "\n\n"
        out += "end\n\n"
    return out + "end " + NS + "\n"


def audit(headers):
    source = (ROOT / "scripts/Audit.template.txt").read_text()
    imports = ["import all " + LIB + "." + path.stem for path in FILES]
    imports.append("import all " + CONFIG["solution_module"])
    source = source.replace("__IMPORTS__", "\n".join(imports))
    source = source.replace("__PAPER_RESULTS__", "  [" + ",\n   ".join(
        f'("{name}", ``{NS}.Proof.{name})' for name in headers) + "]")
    return source.replace("__SOLUTION_RESULTS__", "  [" + ",\n   ".join(
        "``" + name for name in CONFIG["theorem_names"]) + "]")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    headers = signatures()
    for path, expected in {
        PAL / "Challenge.lean": wrapper(headers, True),
        PAL / "Solution.lean": wrapper(headers, False),
        PAL / "comparator.json": json.dumps(CONFIG, indent=2) + "\n",
        ROOT / "scripts/Audit.lean": audit(headers),
    }.items():
        if args.check:
            assert path.read_text() == expected, path
        else:
            path.write_text(expected)


if __name__ == "__main__":
    main()
