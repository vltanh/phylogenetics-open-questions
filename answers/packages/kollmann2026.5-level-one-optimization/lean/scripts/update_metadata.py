#!/usr/bin/env python3
"""Write or check the proof alignment in Comparator order."""
from pathlib import Path
import argparse
import json

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/BlockCover"
out = palomar / "formalization.yaml"
title = "Computing minimum cherry-picking covers on short-cycle networks"
scope = ("For binary level-one networks, the tree-child covering number is finite exactly for trees and trees attached to a sole root gall of cycle length at most four. Its finite value equals the orchard minimum. On short galls the orchard minimum has a product formula under a nesting condition. At a diamond with packed attachments of weights x, y, m all exceeding one, the survival minimum is (xy+1)m and the maximum incompatible family has size xym. Joining two such diamonds at a fork or triangle saves the product of their hybrid weights over the independent product. The orchard recurrence allows thick diamonds along one chain with a restriction on descent through the hybrid, and separately a pair at the top fork or triangle. It supports indexed optimal rows. The unrestricted polynomial-time problem remains open.")


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    statements = [
        {"lean": "BlockCoverChallenge." + name, "source": source,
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
                           "msc2020": ["05C20", "05C85", "92D15"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": ("How many cherry-picking sequences are needed to reduce "
                       "all subtrees of a phylogenetic tree?"),
             "authors": ["Bálint Kollmann", "Yukihiro Murakami", "Takatora Suzuki"],
             "id": "arXiv:2608.19916v2", "type": "preprint",
             "location": "Sections 3 and 7, Appendix A",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "On Cherry-picking and Network Containment",
             "authors": ["Remie Janssen", "Yukihiro Murakami"],
             "id": "arXiv:1812.08065v2", "type": "preprint",
             "location": "Definition 12 and Corollary 3",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Finding agreement cherry-reduced subnetworks in level-1 networks",
             "authors": ["Kaari Landry", "Olivier Tremblay-Savard", "Manuel Lafond"],
             "id": "arXiv:2305.00033", "type": "preprint",
             "location": "Sections 2.1 and 4.2",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Directed graph proofs, kernel evaluation of local rows and finite rectangles, "
            "proof dependency comparison and all-module axiom audit."
        )}]},
        "status": {"question_status": "Partial", "result_status": "Partial", "scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"],
                   "main_results": [
                       {"declaration": name, "file": "palomar/BlockCover/Solution.lean",
                        "sorry_count": 0, "comparator_config": "palomar/BlockCover/comparator.json"}
                       for name in cfg["theorem_names"]
                   ]},
        "review": {"status": "AI reviewed and Lean verified", "notes": (
            "The manuscript and Lean statements share the root convention, switching "
            "displays, effective rows, survival condition and nesting and pairing hypotheses. "
            "Independent enumeration checks small cases and the indexed portfolios."
        )},
        "fidelity": {"divergences": (
            "Lean proves the graph projections, ordinary and survival optima, maximum incompatibility for a thick diamond with packed children and the complete binary level-one tree-child classification. The Python implementation and its cost analysis are outside Lean."
        )},
        "alignment": {"namespace": "BlockCoverChallenge", "statements": statements},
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
