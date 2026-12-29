#!/usr/bin/env python3
"""Write or check the proof alignment in Comparator order."""
from pathlib import Path
import argparse
import json

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/CoopMinimumFaces"
out = palomar / "formalization.yaml"
title = "Minimum-face COOP networks from unweighted disk fillings"
scope = (
    "For circular split metrics with fixed taxon order, the face optimum is the "
    "minimum number of interior vertices of a triangulated disk meeting unweighted "
    "boundary distance requirements. Maximum requirement r gives a "
    "2^{O(r log(r+2))} poly(L) construction. Decision belongs to NP. "
    "The largest optimum on n taxa is (1/6 + o(1)) n^2. "
    "Unrestricted polynomial-time solvability and NP-hardness remain open."
)


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    statements = [
        {"lean": "CoopMinimumFaces." + name, "source": source,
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
        "repository": {"role": "substantive-development"},
        "classification": {"arxiv": ["q-bio.PE", "math.CO", "cs.DS"],
                           "msc2020": ["05C10", "05C85", "92D15"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": "Optimizing phylogenetic networks for circular split systems",
             "authors": ["Paul Phipps", "Sergey Bereg"],
             "id": "doi:10.1109/TCBB.2011.109", "type": "article",
             "location": "Sections 1, 2 and 6, p. 546",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Paths and Intersections: Repelling Pairs",
             "authors": ["Yu Chen", "Pavlo Pylyavskyy", "Zihan Tan"],
             "id": "arXiv:2607.02883v2", "type": "preprint",
             "location": "Section 2 and Theorems 1, 23 and 36",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "A discrete view of Gromov's filling area conjecture",
             "authors": ["Joseph Briggs", "Chris Wells"],
             "id": "arXiv:2602.17859", "type": "preprint",
             "location": "Lower bound on the number of vertices of an isometric filling",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Filling minimality of Finslerian 2-discs",
             "authors": ["Sergei Ivanov"], "id": "arXiv:0910.2257", "type": "article",
             "location": "Section 3, area of cyclic maps",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Discrete surfaces with length and area and minimal fillings of the circle",
             "authors": ["Marcos Cossarini"], "id": "arXiv:2009.02415", "type": "preprint",
             "location": "Discrete area of fillings",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "An Upper Bound for Discrete Isometric Filling of Cycles",
             "authors": ["Runtai He"],
             "id": "arXiv:2605.08909", "type": "preprint",
             "location": "Concentric annular fillings",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean rotation systems, permutation surgery, interval cuts, packing "
            "exchange, recursive shellings and Monge inequalities. Local proof "
            "dependency checks and axiom inspection cover the library and Solution."
        )}]},
        "status": {"question_status": "Partial", "result_status": "Partial", "scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"],
                   "main_results": [
                       {"declaration": name, "file": "palomar/CoopMinimumFaces/Solution.lean",
                        "sorry_count": 0, "comparator_config": "palomar/CoopMinimumFaces/comparator.json"}
                       for name in cfg["theorem_names"]
                   ]},
        "review": {"status": "AI reviewed and Lean verified", "notes": (
            "Lean proves the rotation-system duality and constructs a normalized "
            "network from an admissible numerical shelling. The proof map identifies "
            "the geometric arguments. Area bounds follow from integer distance labels, "
            "geodesic intersections and boundary cancellation. Independent tests compare disk searches, "
            "interval cuts and rational distances."
        )},
        "fidelity": {"divergences": (
            "The shelling theorem takes numerical boundary conditions, and the "
            "profile algebra takes ordered matrix inequalities. The area bounds assume "
            "oriented incidence and geodesic data. Disk topology, asymptotics, geometric triangulation "
            "arguments, the equivalence with drawings, complexity estimates and the "
            "executable algorithms are outside Lean."
        )},
        "alignment": {"namespace": "CoopMinimumFaces", "statements": statements},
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
