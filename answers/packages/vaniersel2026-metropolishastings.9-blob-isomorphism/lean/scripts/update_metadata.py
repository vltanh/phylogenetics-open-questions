#!/usr/bin/env python3
"""Write or check the proof alignment in Comparator order."""
from pathlib import Path
import argparse
import json

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/BlobIsomorphism"
out = palomar / "formalization.yaml"
title = "Bridge markers and exact symmetry counts for binary semi-directed networks"
scope = (
    "The comparison preserves vertex maps and their number on finite mixed networks "
    "with binary rooted-partner data. Lean proves the bridge and port correspondence, "
    "the reduction to coloured simple graphs of maximum degree three, their rank-dependent "
    "size bounds, the power-of-two formula, pair constraints, their count and the search recurrence."
)


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    statements = [
        {"lean": "BlobIsomorphism." + name, "source": source,
         "module": cfg["solution_module"], "status": "lean-verified"}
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
        "classification": {"arxiv": ["q-bio.PE", "math.CO"],
                           "msc2020": ["92D15", "05C90", "05C85"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": "Metropolis-Hastings Sampling of Phylogenetic Networks: Correcting for Symmetries",
             "authors": ["Leo van Iersel", "Remie Janssen", "Mark Jones", "Yukihiro Murakami",
                         "Christopher Reichling"],
             "id": "arXiv:2608.12430", "type": "preprint",
             "location": "Section 4.2, p. 23 and Appendix B",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Exploring spaces of semi-directed level-1 networks",
             "authors": ["Simone Linz", "Kristina Wicke"],
             "id": "doi:10.1007/s00285-023-02004-5", "type": "paper",
             "location": "Section 2 and Lemma 3.1",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Isomorphism of graphs of bounded valence can be tested in polynomial time",
             "authors": ["Eugene M. Luks"],
             "id": "doi:10.1016/0022-0000(82)90009-5", "type": "paper",
             "location": "Section 2, trivalent graphs",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean elaboration, dependency and declaration audits, direct permutation "
            "tests, graph expansion checks and synthetic timing experiments."
        )}]},
        "status": {"scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"]},
        "review": {"status": "agent-reviewed", "notes": (
            "The library and Solution are checked by Lake and an all-module axiom audit. "
            "The executable checks compare whole mixed-graph permutations with blob counts."
        )},
        "fidelity": {"divergences": (
            "The proof models a rooted partner by residual directed arcs and explicit "
            "suppression, degree and reticulation laws. The cycle rank uses the half-edge "
            "identity. Lean proves exact combinatorial reductions, matrix translation constraints, the count given a solution and component indices, and the recursion bound. "
            "Bridge-finding, sorting, the uncoloured gadget, time estimates, third-party "
            "algorithms, executable implementations and performance observations are outside "
            "the kernel proof. Uniform practical performance remains an empirical question."
        )},
        "alignment": {"namespace": "BlobIsomorphism", "statements": statements},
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
