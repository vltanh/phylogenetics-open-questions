#!/usr/bin/env python3
"""Write or check the proof alignment in Comparator order."""
from pathlib import Path
import argparse
import json

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/FixedTreeParsimony"
out = palomar / "formalization.yaml"
title = "Fixed-tree parsimony with horizontal transfers"
scope = (
    "The exact Simple Max Cut reduction covers binary columns and every prescribed "
    "block partition, including pairwise distinct observed rows. Pendant witnesses "
    "meet both clock tests. The reduction from ordinary parsimony preserves the "
    "one-block threshold. Further results bound the transfer count of reduced "
    "dual-clock networks and justify the switching, message and time tables."
)


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    statements = [
        {"lean": "FixedTreeParsimonyChallenge." + name, "source": source,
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
                           "msc2020": ["05C85", "68Q17", "92D15"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": "Efficient parsimony-based methods for phylogenetic network reconstruction",
             "authors": ["Guohua Jin", "Luay Nakhleh", "Sagi Snir", "Tamir Tuller"],
             "id": "doi:10.1093/bioinformatics/btl313", "type": "article",
             "location": "Definition 1, Section 4 and Section 6, p. e128",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Reconstructing Phylogenetic Networks Using Maximum Parsimony",
             "authors": ["Luay Nakhleh", "Guohua Jin", "Fengmei Zhao", "John Mellor-Crummey"],
             "id": "doi:10.1109/CSB.2005.47", "type": "article",
             "location": "Section 2 and Definitions 4 and 5",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Phylogenetic Networks: Modeling, Reconstructibility, and Accuracy",
             "authors": ["Bernard M. E. Moret", "Luay Nakhleh", "Tandy Warnow", "C. Randal Linder",
                         "Anna Tholse", "Anneke Padolina", "Jerry Sun", "Ruth Timme"],
             "id": "doi:10.1109/TCBB.2004.10", "type": "article",
             "location": "Definitions 1 to 4",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Some simplified NP-complete graph problems",
             "authors": ["M. R. Garey", "D. S. Johnson", "L. Stockmeyer"],
             "id": "doi:10.1016/0304-3975(76)90059-1", "type": "article",
             "location": "Theorem 1.2",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "The Steiner problem in phylogeny is NP-complete",
             "authors": ["L. R. Foulds", "R. L. Graham"],
             "id": "doi:10.1016/S0196-8858(82)80004-3", "type": "article",
             "location": "Binary hypercube reduction",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean proofs on rooted binary trees, explicit graph switchings, original "
            "branch masks and conditional costs. The local audit inspects all library "
            "and Solution declarations and compares proof dependencies with the paper."
        )}]},
        "status": {"question_status": "Claimed", "result_status": "Claimed",
                   "scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"],
                   "main_results": [
                       {"declaration": name, "file": "palomar/FixedTreeParsimony/Solution.lean",
                        "sorry_count": 0, "comparator_config": "palomar/FixedTreeParsimony/comparator.json"}
                       for name in cfg["theorem_names"]
                   ]},
        "review": {"status": "AI reviewed and Lean verified", "notes": (
            "Primary source definitions distinguish block scoring from independent sites "
            "and network selection from display selection. Exact tests enumerate placements, "
            "contract clock equalities, compare switchings and check the decoded cuts."
        )},
        "fidelity": {"divergences": (
            "Lean proves finite threshold equivalences, assignment bounds, a quadratic "
            "bound for reduced networks with both clocks, and identities for the search. "
            "The external complexity results, polynomial encodings, passive and reciprocal "
            "layer arguments, algorithm implementations and work estimates are outside Lean."
        )},
        "alignment": {"namespace": "FixedTreeParsimonyChallenge", "statements": statements},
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
