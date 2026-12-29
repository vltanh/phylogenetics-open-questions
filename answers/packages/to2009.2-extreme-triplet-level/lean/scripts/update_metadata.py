"""Render or check the statement map and scope in Comparator order."""

import argparse
import json
from pathlib import Path
import re

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/ReflectiveLevel"
out = palomar / "formalization.yaml"
title = "Minimizing network level for full rooted triplet profiles"
scope = (
    "Containment at a given level is NP-hard under the full-profile promise, even on "
    "SN-trivial profiles. The finite reduction proves reflectivity, the table size and "
    "the Vertex Cover equivalence. The optimum encodes minimum cover size, giving "
    "APX-hardness and a recognizable APX-complete family. Canonical quotients admit polynomial certificates "
    "and an exact algorithm fixed-parameter tractable in the optimum containing level. "
    "Reflection and containment agree through level one and can differ at level two."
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
        {"lean": "ReflectiveLevelChallenge." + name, "source": source[label],
         "module": cfg["solution_module"], "status": "lean-verified"}
        for _, name, label in json.loads((root / "scripts/targets.json").read_text())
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
        "classification": {"arxiv": ["cs.DS", "q-bio.PE", "math.CO"],
                           "msc2020": ["92D15", "05C85", "68Q17"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": "Level-k phylogenetic networks are constructable from a dense triplet set in polynomial time",
             "authors": ["Thu-Hien To", "Michel Habib"],
             "id": "doi:10.1007/978-3-642-02441-2_25", "type": "paper",
             "location": "Section 1, p. 276, Section 2 and Section 4, p. 287",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Constructing the simplest possible phylogenetic network from triplets",
             "authors": ["Leo van Iersel", "Steven Kelk"],
             "id": "doi:10.1007/s00453-009-9333-0", "type": "paper",
             "location": "Section 5, Observation 3, Lemma 4 and Theorem 4",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Some APX-completeness results for cubic graphs",
             "authors": ["Paola Alimonti", "Viggo Kann"], "id": "doi:10.1016/S0304-3975(98)00158-3",
             "type": "paper", "location": "Theorem 3.1 and page 129",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Which problems have strongly exponential complexity?",
             "authors": ["Russell Impagliazzo", "Ramamohan Paturi", "Francis Zane"],
             "id": "doi:10.1006/jcss.2001.1774", "type": "paper", "location": "Section 2",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Reducibility among combinatorial problems",
             "authors": ["Richard M. Karp"], "id": "doi:10.1007/978-1-4684-2001-2_9",
             "type": "paper", "location": "Node Cover",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean, Mathlib, declaration and dependency audits, Comparator and Python graph checks."
        )}]},
        "status": {"question_status": "Claimed", "result_status": "Claimed",
                   "scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"]},
        "review": {"status": "AI reviewed and Lean verified", "notes": (
            "The library and Solution pass the declaration audit. Comparator checks the "
            "statements against Challenge. Independent checks compare the reduction table "
            "to network realizations and exercise certificate extraction and the search."
        )},
        "fidelity": {"divergences": (
            "Lean proves the finite reduction in both directions, with the exact table "
            "size, cover recovery and error bounds, the tests for mobile labels and "
            "zone access, the numerical component transfer and finite search. Tree decoding, "
            "the greedy component argument, external hardness and sparsification results, "
            "asymptotic analysis, the polynomial implementation of the "
            "map and verifier, and the Python code are outside Lean. The nonempty taxon "
            "convention is explicit in the factorization, with an empty counterexample."
        )},
        "alignment": {"namespace": "ReflectiveLevelChallenge", "statements": statements},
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
