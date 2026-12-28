#!/usr/bin/env python3
"""Write or check the proof alignment in Comparator order."""
from pathlib import Path
import argparse
import json

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/TripartitionFibres"
out = palomar / "formalization.yaml"
title = "How many tree-child networks share their tripartitions?"
scope = (
    "On n >= 2 leaves the largest binary tree-child multiset fibre has size (n-2)! "
    "and each multiset fibre has a permanent formula. For N = n-1, the maximum set "
    "fibre lies within a factor (2N+1)^(2 floor(sqrt(N))+1) of (2N-1)!!. "
    "B and AB weighting preserve both equivalences. Arbitrary hybrid indegree "
    "allows an infinite set fibre for n >= 2 and exponentially large multiset "
    "fibres in the vertex count for fixed n >= 3."
)


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    statements = [
        {"lean": "TripartitionFibresChallenge." + name, "source": source,
         "module": "TripartitionFibres." + module, "status": "lean-verified"}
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
                           "msc2020": ["05C30", "05C20", "92D15"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": "Tripartitions do not always discriminate phylogenetic networks",
             "authors": ["Gabriel Cardona", "Francesc Rosselló", "Gabriel Valiente"],
             "id": "doi:10.1016/j.mbs.2007.11.003", "type": "article",
             "location": "Sections 3, 9 and 10, especially Figure 12 and page 369",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean on finite acyclic graphs with list paths, dominator sets and labelled "
            "isomorphisms. The library and Solution audit checks axiom use and "
            "extracts manuscript dependencies."
        )}]},
        "status": {"question_status": "Claimed", "result_status": "Claimed",
                   "scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"],
                   "main_results": [
                       {"declaration": item["lean"], "file": item["module"].replace(".", "/") + ".lean",
                        "sorry_count": 0, "comparator_config": "palomar/TripartitionFibres/comparator.json"}
                       for item in statements
                   ]},
        "review": {"status": "AI reviewed and Lean verified", "notes": (
            "Direct checks of small binary tree-child networks compare all multiset "
            "fibre sizes with the matching formula. Path enumeration checks weights, "
            "and construction tests cover completions, pivots and arbitrary indegrees."
        )},
        "fidelity": {"divergences": (
            "Lean states finite family bounds, exact greatest cardinalities, weighted "
            "equivalences and graph constructions. The permanent is the cardinality "
            "of the acceptable permutations. Logarithmic asymptotics, finiteness "
            "from total arc count and the computational enumeration are manuscript "
            "deductions or independent checks."
        )},
        "alignment": {"namespace": "TripartitionFibresChallenge", "statements": statements},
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
