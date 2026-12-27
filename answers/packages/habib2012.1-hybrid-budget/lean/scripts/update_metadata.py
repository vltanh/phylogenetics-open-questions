#!/usr/bin/env python3
"""Render or check source alignment and theorem scope in Comparator order."""

import argparse
import json
from pathlib import Path

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/HybridBudget"
out = palomar / "formalization.yaml"
title = "Counting hybrid vertices under a level bound for dense rooted triplets"
scope = (
    "Tree-compatible SN-set contraction with a dominating representative preserves every "
    "hybrid budget and gives a unique core up to relabelling. A core on p taxa admits "
    "an exact finite search at every cap through p minus one hybrids. For fully ambiguous "
    "modules the cap-dependent lower bound is attained at caps two and three for every "
    "binary macro tree. Caterpillar groups attain sharp bounds at levels four and five, "
    "as do clade partitions that meet the lower bound on the number of groups. Fixed-parameter tractability in the level alone remains open."
)


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    statements = [
        {"lean": "HybridBudgetChallenge." + name, "source": source,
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
            {"title": "Constructing a minimum phylogenetic network from a dense triplet set",
             "authors": ["Michel Habib", "Thu-Hien To"],
             "id": "doi:10.1142/S0219720012500138", "type": "paper",
             "location": "Sections 2, 5 and 6, especially p. 1250013-29",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Uniqueness, intractability and exact algorithms: reflections on level-k phylogenetic networks",
             "authors": ["Leo van Iersel", "Steven Kelk", "Matthias Mnich"],
             "id": "arXiv:0712.2932", "type": "paper",
             "location": "Section 3, Propositions 1 and 2",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean, Mathlib, declaration and dependency audits, Comparator, and Python graph checks."
        )}]},
        "status": {"question_status": "Partial", "result_status": "Partial", "scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"]},
        "review": {"status": "AI reviewed and Lean verified", "notes": (
            "The library and Solution pass the declaration audit. Comparator checks the theorem "
            "statements against Challenge. Independent enumeration tests the search, reduction "
            "and explicit graph constructions on small dense profiles."
        )},
        "fidelity": {"divergences": (
            "Lean uses switching display and connected components after bridge deletion. "
            "The paper explains the connection with triplet subdivisions and undirected blocks. "
            "The executable Lean search returns an optional minimum total. Recovering an "
            "attaining code, generating contractions in polynomial time, the precise Python "
            "implementation and the asymptotic time analysis are outside Lean."
        )},
        "alignment": {"namespace": "HybridBudgetChallenge", "statements": statements},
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
