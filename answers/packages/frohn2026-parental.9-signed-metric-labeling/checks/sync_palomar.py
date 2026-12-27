"""Synchronize independent statement signatures, proof wrappers and audit targets."""

import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1] / "lean"
LIB = "SignedParsimony"
PAL = ROOT / "palomar" / LIB
NS = "SignedParsimonyChallenge"
TARGETS = {
    "exact_boundary_tables": "N hN S label valid x hx",
    "binary_boundary_table": "N hN label valid",
    "binary_signed_exact": "N hN label valid x",
    "balanced_iff_metric_representation": "E",
    "branch_on_balance_deletion": "E D hD hbalance",
    "negative_pairs_matching": "N hs label valid",
    "normal_unbalanced": "N hn hs hr label valid",
    "tree_child_nonempty": "N t S label A",
    "metric_extension": "R F x h",
    "metric_projection": "R F z bound",
    "uniform_extension": "N S label labels A h",
    "uniform_projection": "N S label labels z bound",
    "uniform_additive": "N b S a ha label labels z",
    "uniform_budget": "N b S sub label labels k",
    "uniform_optimum": "N b S sub label labels",
    "uniform_size": "N b S sub label",
    "common_tables": "N hN S label valid",
    "table_shape": "N S label V table h a b hh ha hb",
    "binary_budget": "N hN label valid k",
    "balance_rules": "N hs label valid",
    "disjoint_balance": "N hs hg label valid",
    "positive_switch": "E h",
    "ternary_representation": "E",
    "branch_on_vertices": "E U hu p hp pinned",
    "deletion_subdivision": "E k"
}
FILES = sorted((ROOT / LIB).glob("*.lean"))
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
        if path.stem.endswith("Defs"):
            assert not re.search(r"^(?:theorem|lemma)\s", text, re.M), path
            for dep in re.findall(r"^(?:public )?import (\S+)", text, re.M):
                assert dep == "Mathlib" or (dep.startswith(LIB + ".") and dep.endswith("Defs")), path
        for match in re.finditer(r"^theorem (\w+)[\s\S]*? := by\n", text, re.M):
            name = match[1]
            assert name not in found and match[0].count("theorem ") == 1, name
            found[name] = match[0]
    assert set(found) == set(TARGETS)
    return found


def wrapper(headers, challenge):
    imports = ["TernaryDefs", "StructureDefs", "SplitDefs"] if challenge else ["Main"]
    deps = "\n".join("public import " + LIB + "." + dep for dep in imports)
    out = f"""module

{deps}

set_option autoImplicit false

@[expose] public section

namespace {NS}

open {LIB}

"""
    for name, args in TARGETS.items():
        proof = "sorry" if challenge else f"exact {LIB}.{name} {args}"
        out += headers[name] + "  " + proof + "\n\n"
    return out + "end " + NS + "\n"


def audit(headers):
    source = (ROOT / "scripts/Audit.template.txt").read_text()
    imports = ["import all " + LIB + "." + path.stem for path in FILES]
    imports.append("import all " + CONFIG["solution_module"])
    source = source.replace("__IMPORTS__", "\n".join(imports))
    source = source.replace("__PAPER_RESULTS__", "  [" + ",\n   ".join(
        f'("{name}", ``{LIB}.{name})' for name in headers) + "]")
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
