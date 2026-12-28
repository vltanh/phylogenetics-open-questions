#!/usr/bin/env python3
"""Write or check the proof alignment in Comparator order."""
from pathlib import Path
import argparse
import json

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/LevelOneCover"
out = palomar / "formalization.yaml"
title = "A cut-arc characterization of finite orchard covering"
scope = (
    "A characterization at arbitrary level and degree for simple rooted phylogenetic "
    "networks, using cut arcs and forward-closed sets of marked normalized subgraphs. "
    "The targets are exact displayed trees on all nonempty label subsets. The proofs "
    "cover both root conventions, simultaneous reduction and survivor alignment, "
    "quantitative conversion of covers by final survivor, smallest failures, the "
    "binary level-one criterion and a unique missed quartet."
)


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    statements = [
        {"lean": "LevelOneCoverChallenge." + name, "source": source,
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
             "location": "Sections 2 and 7, Appendix A",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "On Cherry-picking and Network Containment",
             "authors": ["Remie Janssen", "Yukihiro Murakami"],
             "id": "arXiv:1812.08065v2", "type": "preprint",
             "location": "Theorem 4 and Corollary 3",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Finding agreement cherry-reduced subnetworks in level-1 networks",
             "authors": ["Kaari Landry", "Olivier Tremblay-Savard", "Manuel Lafond"],
             "id": "arXiv:2305.00033", "type": "preprint",
             "location": "Sections 2.1 and 4.2",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean proofs for finite directed acyclic graphs, executable suppression, "
            "switching and mask search, kernel evaluation of concrete examples, proof "
            "dependency comparison and all-module axiom audit."
        )}]},
        "status": {"question_status": "Claimed", "result_status": "Claimed", "scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"],
                   "main_results": [
                       {"declaration": name, "file": "palomar/LevelOneCover/Solution.lean",
                        "sorry_count": 0, "comparator_config": "palomar/LevelOneCover/comparator.json"}
                       for name in cfg["theorem_names"]
                   ]},
        "review": {"status": "AI reviewed and Lean verified", "notes": (
            "The manuscript and exported signatures use the same degree conventions, "
            "display predicate, reduction semantics and cut rule. The Lake audit checks "
            "the library and Solution. Independent enumeration tests the decision and "
            "witness procedures, including both conventions for cuts at the root."
        )},
        "fidelity": {"divergences": (
            "The formal model uses natural-number identifiers. Equality of cluster "
            "hierarchies is proved equivalent to leaf-preserving isomorphism for "
            "normalized trees. The kernel checks the mask recurrence, Boolean decision "
            "procedures, finite state and certificate bounds. Asymptotic cost, "
            "complexity-class analysis and the Python implementations are outside Lean."
        )},
        "alignment": {"namespace": "LevelOneCoverChallenge", "statements": statements},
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
