#!/usr/bin/env python3
"""Render or check source alignment and theorem scope in Comparator order."""

import argparse
import json
from pathlib import Path

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/CharacterAnchors"
out = palomar / "formalization.yaml"
title = "Recognizing hybrid vertices and their parents from character supports"
scope = (
    "Under Willson's graph and transmission axioms, observed character supports recover "
    "genomes on a fixed network and locate parents of hybrid leaves. Under A1 through "
    "A4 a crossing detects a hybrid, an isolated crossing can force its parents, and "
    "a bounded search over decorated graphs characterizes every forced sampled parent "
    "triple. Active parents give an exact local test for full transmission at a terminal "
    "hybrid. Lean proves the insertion criterion and explicit limits to identification."
)


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    statements = [
        {"lean": "CharacterAnchorsChallenge." + name, "source": source,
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
        "classification": {"arxiv": ["cs.DS", "q-bio.PE"],
                           "msc2020": ["92D15", "05C85"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": "Reconstruction of certain phylogenetic networks from the genomes at their leaves",
             "authors": ["Stephen J. Willson"],
             "id": "doi:10.1016/j.jtbi.2008.02.015", "type": "paper",
             "location": "Sections 2–5, especially Section 5, p. 348",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Properties of normal phylogenetic networks",
             "authors": ["Stephen J. Willson"],
             "id": "doi:10.1007/s11538-009-9449-z", "type": "paper",
             "location": "Abstract, p. 340",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean, Mathlib, declaration and dependency audits, Comparator, and Python graph checks."
        )}]},
        "status": {"question_status": "Claimed", "result_status": "Claimed", "scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"]},
        "review": {"status": "AI reviewed and Lean verified", "notes": (
            "The library and Solution pass the declaration audit. Comparator checks the theorem "
            "statements against Challenge. Independent graph and carrier enumeration tests "
            "the search and the recognition criteria on small tables."
        )},
        "fidelity": {"divergences": (
            "Finite indexed directed graphs represent the network. Mutation sets are "
            "finite sets of natural numbers. The bounded search is a mathematical predicate. "
            "The implementation order, early rejection tests and complexity analysis are "
            "outside Lean. The hidden-parent example verifies temporal assignments. It "
            "does not assert a general equivalence with absence of pseudocycles."
        )},
        "alignment": {"namespace": "CharacterAnchorsChallenge", "statements": statements},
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
