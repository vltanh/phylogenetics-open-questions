#!/usr/bin/env python3
"""Write or check the proof alignment in Comparator order."""
from pathlib import Path
import argparse
import json

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/CoverTransfer"
out = palomar / "formalization.yaml"
title = "Softwired and parental parsimony on phylogenetic networks"
scope = (
    "A reduction from minimum 2-CNF deletion gives hardness below 8 sqrt(5) minus 15 "
    "for a single binary character on temporal normal networks with terminal leaf "
    "reticulations. A score budget and the number of reticulations without ordinary "
    "taxon paths yield a single-exponential algorithm. For binary tree-child networks "
    "there is a randomized square-root logarithmic approximation. Analogous bounds "
    "hold for parental parsimony at depth one. Nested terminal preferences give "
    "a factor two. Orchard instances admit a linear gap with one omnian per path."
)


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    statements = [
        {"lean": "CoverTransfer." + name, "source": source,
         "module": "CoverTransfer." + module, "status": "lean-verified"}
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
                           "msc2020": ["05C85", "68W25", "92D15"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": "A 2-approximation algorithm for the softwired parsimony problem on binary, tree-child phylogenetic networks",
             "authors": ["Martin Frohn", "Steven Kelk"],
             "id": "doi:10.1007/s10479-024-06452-0", "type": "article",
             "location": "Formulations 3 and 4, Proposition 4 and Section 5",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "On computing the maximum parsimony score of a phylogenetic network",
             "authors": ["Mareike Fischer", "Leo van Iersel", "Steven Kelk", "Celine Scornavacca"],
             "id": "doi:10.1137/140959948", "type": "article",
             "location": "Theorem 4.3, Lemma 4.5, Corollary 4.6 and Section 7",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "The parental parsimony problem on binary, tree-child phylogenetic networks",
             "authors": ["Martin Frohn"],
             "id": "arxiv:2606.26919v3", "type": "preprint",
             "location": "Algorithms 2 and 3, Theorems 1 and 2 and Proposition 5",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Improved maximum parsimony models for phylogenetic networks",
             "authors": ["Leo van Iersel", "Mark Jones", "Celine Scornavacca"],
             "id": "doi:10.1093/sysbio/syx094", "type": "article",
             "location": "Parental trees and unfolding",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Minimum 2SAT-DELETION: Inapproximability results and relations to Minimum Vertex Cover",
             "authors": ["Miroslav Chlebík", "Janka Chlebíková"],
             "id": "doi:10.1016/j.dam.2006.04.039", "type": "article",
             "location": "Theorems 9 and 10",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean on ordered ports, finite acyclic parent maps, two-copy tree costs "
            "and forest rounding. Audit of library and Solution declarations, "
            "interface checks and comparison of manuscript and proof dependencies."
        )}]},
        "status": {"question_status": "Claimed", "result_status": "Claimed",
                   "scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"],
                   "main_results": [
                       {"declaration": item["lean"], "file": item["module"].replace(".", "/") + ".lean",
                        "sorry_count": 0, "comparator_config": "palomar/CoverTransfer/comparator.json"}
                       for item in statements
                   ]},
        "review": {"status": "AI reviewed and Lean verified", "notes": (
            "The lower and upper bounds use separate source theorems. Small examples "
            "check switching and extension scores, incidence decoding, LP constraints, "
            "parental copies, likelihood sums, tagged clauses and nested preferences."
        )},
        "fidelity": {"divergences": (
            "Lean covers the incidence cost identities and decoding, local propagation "
            "and LP examples, finite clause reductions, parental recurrence and menu "
            "bounds, likelihood inequalities and rounding on a forest. The surrounding "
            "graph realizations, interpretation of cited pseudocode, universal bit family, "
            "LP and 2-SAT solvers, external source results, complexity consequences and "
            "executable tests are outside the formal statements."
        )},
        "alignment": {"namespace": "CoverTransfer", "statements": statements},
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
