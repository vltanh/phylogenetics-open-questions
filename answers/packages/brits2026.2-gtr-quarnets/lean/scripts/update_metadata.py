"""Render or check the statement map and scope in Comparator order."""

import argparse
import json
from pathlib import Path
import re

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/GTRQuarnets"
out = palomar / "formalization.yaml"
title = "Pointwise identification of level-one networks under GTR"
scope = (
    "The stationary GTR displayed-tree law with one generator per network identifies "
    "binary semi-directed level-one topology pointwise, modulo triangle directions. "
    "The alphabet has at least three states, branch lengths are positive, and inheritance "
    "weights are interior. Commuting edge-specific reversible channels with all "
    "nonconstant spectra in (0,1) suffice. The local proof covers double triangles with tied pair products. "
    "At unrestricted level a theta and a triangle have identical F81 pattern laws "
    "under one generator, including common grafted subtrees."
)


def locations():
    paper = (root.parent / "docs/paper.tex").read_text()
    labels = re.findall(r"\\begin\{(theorem|lemma|proposition|corollary)\}(?:\[.*?\])?\\label\{([^}]+)\}", paper)
    return {label: f"{kind.capitalize()} {i} ({label})"
            for i, (kind, label) in enumerate(labels, 1)}


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    source = locations()
    statements = [
        {"lean": "GTRQuarnetsChallenge." + name, "source": source[label],
         "module": cfg["solution_module"], "status": "lean-verified"}
        for _, name, label, _ in json.loads((root / "scripts/targets.json").read_text())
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
        "classification": {"arxiv": ["q-bio.PE", "math.PR", "math.CO"],
                           "msc2020": ["92D15", "60J27", "05C05"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": "On Tree-Network Distinguishability and Full Identifiability of Phylogenetic Networks",
             "authors": ["Jari Brits", "Niels Holtgrefe", "Leo van Iersel", "Samuel Martin"],
             "id": "arXiv:2607.12919v3", "type": "paper",
             "location": "Section 2, Theorem 4.9, Section 6 on page 24",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Reconstructing semi-directed level-1 networks using few quarnets",
             "authors": ["Martin Frohn", "Niels Holtgrefe", "Leo van Iersel", "Mark Jones", "Steven Kelk"],
             "id": "doi:10.1016/j.jcss.2025.103655", "type": "paper",
             "location": "Figure 2 and Theorem 14",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean, Mathlib, declaration and dependency audits, Comparator and rational probability checks."
        )}]},
        "status": {"question_status": "Claimed", "result_status": "Claimed",
                   "scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"]},
        "review": {"status": "AI reviewed and Lean verified", "notes": (
            "The library and Solution pass the declaration audit. Comparator checks the "
            "statements against Challenge. Independent exact pruning exercises the cut identities, "
            "cycle recovery, unequal-rate ties and the GTR overlap."
        )},
        "fidelity": {"divergences": (
            "Lean takes the ordinary-state marginal restrictions on the tree of sectors and "
            "a finite weighted eigenbasis representation of reversible generators or commuting channels. "
            "It proves the basis transfer, rotation invariance, trinet and quartet tests, sector incidence "
            "isomorphism, and F81 equality for arbitrary messages. The graph-to-restriction "
            "argument, finite spectral theorem, graph interpretation of the overlap, "
            "query implementation and numerical fixtures are outside Lean."
        )},
        "alignment": {"namespace": "GTRQuarnetsChallenge", "statements": statements},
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
