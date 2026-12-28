#!/usr/bin/env python3
"""Write or check the proof alignment in Comparator order."""
from pathlib import Path
import argparse
import json

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/NetworkNodalBounds"
out = palomar / "formalization.yaml"
title = "A finite formula for the nodal diameter of tree-child time-consistent networks"
scope = (
    "Finite formulas give the exact ordered split nodal diameter for all n >= 2 "
    "in the full tree-child time-consistent class. Event arrays describe every "
    "network up to isomorphism. The formulas take exponential work. A rank "
    "estimate gives a cubic upper bound, and reversal gives the exact diameter "
    "in a fixed-leaf binary family. A simpler closed form and sharp asymptotics "
    "remain open."
)


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    statements = [
        {"lean": "NetworkNodalBoundsChallenge." + name, "source": source,
         "module": "NetworkNodalBounds." + module, "status": "lean-verified"}
        for module, name, source in json.loads((root / "scripts/targets.json").read_text())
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
        "repository": {"role": "substantive-development"},
        "classification": {"arxiv": ["q-bio.PE", "math.CO", "cs.DS"],
                           "msc2020": ["05C12", "05C20", "92D15"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": "Metrics for Phylogenetic Networks II: Nodal and Triplets Metrics",
             "authors": ["Gabriel Cardona", "Mercè Llabrés", "Francesc Rosselló", "Gabriel Valiente"],
             "id": "doi:10.1109/TCBB.2008.127", "type": "article",
             "location": "Sections 2 and 4, especially the question on page 460",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean on finite acyclic graphs with list paths, isomorphisms and a bounded "
            "Boolean path recurrence. The library and Solution audit checks axiom "
            "use and extracts manuscript dependencies."
        )}]},
        "status": {"question_status": "Claimed", "result_status": "Claimed",
                   "scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"],
                   "main_results": [
                       {"declaration": item["lean"], "file": item["module"].replace(".", "/") + ".lean",
                        "sorry_count": 0, "comparator_config": "palomar/NetworkNodalBounds/comparator.json"}
                       for item in statements
                   ]},
        "review": {"status": "AI reviewed and Lean verified", "notes": (
            "Executable checks compare event arrays against inverse reductions, test "
            "both diameter formulas on small inputs, and recover binary witnesses "
            "by relative permutations."
        )},
        "fidelity": {"divergences": (
            "Lean proves the event representation, exact support and integer logarithm "
            "formulas, finite upper bounds and sharp fixed-leaf family diameter. "
            "The complexity estimate, asymptotic coefficients and numerical "
            "diameters from exhaustive computation are outside Lean."
        )},
        "alignment": {"namespace": "NetworkNodalBoundsChallenge", "statements": statements},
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
