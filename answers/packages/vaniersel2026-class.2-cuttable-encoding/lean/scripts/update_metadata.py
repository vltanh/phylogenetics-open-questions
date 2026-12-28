#!/usr/bin/env python3
"""Render or check source alignment and theorem scope in Comparator order."""

import argparse
import json
from pathlib import Path

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/CuttableEncoding"
out = palomar / "formalization.yaml"
title = "Distances, quartets and embedded quarnets of cuttable networks"
scope = (
    "For every positive cuttability parameter, Lean proves non-injectivity of unit "
    "shortest leaf distances and a separate joint collision for displayed quartets "
    "and positive integer shortest distances. It proves reconstruction of covered "
    "binary cores from unit marker distances, and of assembled graphs from normalized "
    "quarnet data on branch partitions, lengths, word traces and local kernel placements. "
    "The residual forest condition follows for the competitor. For distinct bridge splits, "
    "unit lengths allow common-exposure tests in place of length data."
)


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    statements = [
        {"lean": "CuttableEncodingChallenge." + name, "source": source,
         "module": cfg["solution_module"], "status": "lean-verified"}
        for _, name, source in json.loads((root / "scripts/targets.json").read_text())
    ]
    if [item["lean"] for item in statements] != cfg["theorem_names"]:
        raise SystemExit("Comparator order and manuscript alignment differ.")
    return {
        "version": "v0.4",
        "project": {
            "name": title, "authors": ["The-Anh Vu-Le"],
            "responsible_maintainers": ["The-Anh Vu-Le"],
            "license": "Apache-2.0", "description": scope,
        },
        "classification": {"arxiv": ["math.CO", "q-bio.PE"],
                           "msc2020": ["92D15", "05C12", "05C60"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": "A Class of Unrooted Phylogenetic Networks Inspired by the Properties "
                      "of Rooted Tree-Child Networks",
             "authors": ["Leo van Iersel", "Mark Jones", "Simone Linz", "Norbert Zeh"],
             "id": "arXiv:2603.07000", "type": "preprint",
             "location": "Definition 1 and Section 6, p. 20",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Combinatorial properties of triplet covers for binary trees",
             "authors": ["Stefan Grünewald", "Katharina T. Huber", "Vincent Moulton", "Mike Steel"],
             "id": "doi:10.1016/j.aam.2018.04.002", "type": "paper",
             "location": "Theorem 2.1 and Proposition 2.2",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Level-2 networks from shortest and longest distances",
             "authors": ["Katharina T. Huber", "Leo van Iersel", "Remie Janssen", "Mark Jones",
                         "Vincent Moulton", "Yukihiro Murakami"],
             "id": "doi:10.1016/j.dam.2021.09.026", "type": "paper",
             "location": "Theorems 1 and 4, Corollary 4, Figure 1",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Leaf-reconstructibility of phylogenetic networks",
             "authors": ["Leo van Iersel", "Vincent Moulton"],
             "id": "doi:10.1137/17M1111930", "type": "paper",
             "location": "Definition 8.1 and Corollary 8.7",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean, Mathlib, declaration and dependency audits, Comparator, and Python graph checks."
        )}]},
        "status": {"scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"]},
        "review": {"status": "agent-reviewed", "notes": (
            "The library and Solution pass the declaration audit. Comparator checks the theorem "
            "statements against Challenge. Synthetic tests exercise four-leaf restrictions, "
            "distance collisions, forest reconstruction and walk identities."
        )},
        "fidelity": {"divergences": (
            "The covered reconstruction starts at the core after deleting leaves. Both "
            "collisions quantify over actual labelled binary graphs. The quarnet theorems "
            "start with normalized observations, aligned port sets and a common wiring rule. "
            "The derivation of these inputs from all four-leaf subdivision displays, including "
            "essential reduction and the decorated parse, is a manuscript argument. The maximum "
            "display proof for hidden branches and recursive leaf deletions are in the paper. Complexity, "
            "finite programs and the published low-level comparisons lie outside Lean."
        )},
        "alignment": {"namespace": "CuttableEncodingChallenge", "statements": statements},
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
