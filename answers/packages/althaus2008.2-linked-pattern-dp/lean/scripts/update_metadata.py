#!/usr/bin/env python3
"""Write or check the proof alignment in Comparator order."""
from pathlib import Path
import argparse
import json

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/LinkedPattern"
out = palomar / "formalization.yaml"
title = "Fast linked parsimony with one recombination"
scope = (
    "For the one-recombination unit-cost objective with nonnegative rational switch "
    "penalty, a Hamming minimum spanning tree gives a 2(1-1/n)-approximation. "
    "A single order bounds the mutation cost on both displays. Ordered mismatch "
    "blocks accelerate exact pair scoring. The exact profile search shares work "
    "across histories and uses one representative per full row with padding to four."
)


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    statements = [
        {"lean": "LinkedPatternChallenge." + name, "source": source,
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
                           "msc2020": ["05C85", "68W25", "92D15"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": "Reconstructing Phylogenetic Networks with One Recombination",
             "authors": ["Ernst Althaus", "Rouven Naujoks"],
             "id": "doi:10.1007/978-3-540-68552-4_21", "type": "article",
             "location": "WEA 2008, Sections 2, 4.2 to 4.5 and 6, p. 287",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Toward Defining the Course of Evolution: Minimum Change for a Specific Tree Topology",
             "authors": ["Walter M. Fitch"],
             "id": "doi:10.1093/sysbio/20.4.406", "type": "article",
             "location": "Fitch recurrence", "relationship": "background",
             "author_endorsement": "not-contacted"},
            {"title": "Shortest Connection Networks and Some Generalizations",
             "authors": ["Robert C. Prim"],
             "id": "doi:10.1002/j.1538-7305.1957.tb01515.x", "type": "article",
             "location": "Greedy cut rule", "relationship": "background",
             "author_endorsement": "not-contacted"},
            {"title": "A fast algorithm for Steiner trees",
             "authors": ["L. Kou", "G. Markowsky", "L. Berman"],
             "id": "doi:10.1007/BF00288961", "type": "article",
             "location": "Terminal spanning trees", "relationship": "background",
             "author_endorsement": "not-contacted"},
            {"title": "Speeding Up HMM Decoding and Training by Exploiting Sequence Repetitions",
             "authors": ["Yury Lifshits", "Shay Mozes", "Oren Weimann", "Michal Ziv-Ukelson"],
             "location": "https://logic.pdmi.ras.ru/~yura/papers/lifshits2007speeding.pdf",
             "type": "preprint", "relationship": "background",
             "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean proofs on rooted binary trees, tagged displays, reachability "
            "after cut exchange, ordered dynamic programs and subtree profiles. "
            "Local proof dependency checks and axiom inspection cover the library "
            "and Solution."
        )}]},
        "status": {"question_status": "Claimed", "result_status": "Claimed",
                   "scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"],
                   "main_results": [
                       {"declaration": name, "file": "palomar/LinkedPattern/Solution.lean",
                        "sorry_count": 0, "comparator_config": "palomar/LinkedPattern/comparator.json"}
                       for name in cfg["theorem_names"]
                   ]},
        "review": {"status": "AI reviewed and Lean verified", "notes": (
            "The manuscript gives a polynomial heuristic for arbitrary inputs and "
            "exact acceleration for the pair scan of Algorithm 1. Explicit topology "
            "enumeration, independent display scoring, Kruskal weights and matched "
            "scans test the implementations."
        )},
        "fidelity": {"divergences": (
            "Lean uses a rooted tagged representation of the distinct-edge search "
            "and a declarative minimum-cost condition at each key. The correspondence "
            "with unrooted drawings, implementation details, operation counts, "
            "machine arithmetic and timing experiments are outside Lean. The timing "
            "baseline is a direct implementation of the recurrence, separate from "
            "the authors' pruned executable."
        )},
        "alignment": {"namespace": "LinkedPatternChallenge", "statements": statements},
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
