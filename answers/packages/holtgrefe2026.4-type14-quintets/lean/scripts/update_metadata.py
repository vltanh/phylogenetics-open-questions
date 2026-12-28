#!/usr/bin/env python3
"""Write or check the proof alignment in Comparator order."""
from pathlib import Path
import argparse
import json

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/TypeFourteen"
out = palomar / "formalization.yaml"
title = "Reconstructing type-14 networks from quartet probabilities under the coalescent"
scope = (
    "Finite displayed-tree laws for quintets and sextets, quartet classification, witness "
    "bounds and metric signs. Conditional coalescent quartet contrasts identify end roles "
    "and effective parameters on a top triple. A polynomial determinant certificate "
    "gives generic six-label partition recovery. With two top labels, tied inheritance "
    "separates reversals, homogeneous inheritance admits an explicit inverse and "
    "observable inequalities certify bottom order under bounded error."
)


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    statements = [
        {"lean": "TypeFourteen." + name,
         "source": source, "module": cfg["solution_module"], "status": "lean-verified"}
        for _, name, source in json.loads((root / "scripts/targets.json").read_text())
    ]
    if [entry["lean"] for entry in statements] != cfg["theorem_names"]:
        raise SystemExit("Comparator targets and source alignment differ.")
    return {
        "version": "v0.4",
        "project": {
            "name": title, "authors": ["The-Anh Vu-Le"],
            "responsible_maintainers": ["The-Anh Vu-Le"],
            "license": "Apache-2.0", "description": scope,
        },
        "classification": {"arxiv": ["q-bio.PE", "math.PR"],
                           "msc2020": ["92D15", "60J70", "05C90"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "formalizes", "note": scope},
            {"title": "Encoding level-3 semi-directed phylogenetic networks by quarnets and quinnets",
             "authors": ["Niels Holtgrefe", "Katharina T. Huber", "Leo van Iersel", "Vincent Moulton"],
             "id": "arXiv:2610.07855v1", "type": "preprint",
             "location": "Figure 7 and Lemma 4.4 on p. 13, Section 5 on p. 15",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Beyond Level-1: Identifiability of a Class of Galled Tree-Child Networks",
             "authors": ["Elizabeth S. Allman", "Cécile Ané", "Hector Baños", "John A. Rhodes"],
             "id": "doi:10.1007/s11538-025-01545-8", "type": "paper", "location": "Definition 8",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Finite switch enumeration, exact quartet probabilities and inverse, rooted "
            "coalescent calculations, Lean elaboration, dependency audit and local Comparator replay."
        )}]},
        "status": {"scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"]},
        "review": {"status": "agent-reviewed", "notes": (
            "Local Comparator replay passed with Lean, NanoDa and verified Con-Ron. "
            "The declaration audit checks the proof library and Solution. "
            "Graph-cut and rooted coalescent calculations agree on the exact test cases."
        )},
        "fidelity": {"divergences": (
            "The manuscript interprets the finite split sets on the source graph, derives the "
            "conditional quartet table, couples the sextet models, reconstructs the path from "
            "betweenness and extends the six-label result to larger top sets. "
            "The analytic detection argument in Lean uses independent effective coordinates."
        )},
        "alignment": {"namespace": "TypeFourteen", "statements": statements},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    data = metadata()
    if args.check:
        if yaml.safe_load(out.read_text()) != data:
            raise SystemExit("Metadata differs from the declared targets or proof scope.")
    else:
        out.write_text(yaml.safe_dump(data, sort_keys=False, allow_unicode=True, width=100))
