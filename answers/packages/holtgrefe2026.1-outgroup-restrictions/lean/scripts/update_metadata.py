#!/usr/bin/env python3
"""Write or check the proof alignment in Comparator order."""
from pathlib import Path
import argparse
import json

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/OutgroupRestriction"
out = palomar / "formalization.yaml"
title = "From rooted restrictions to semi-directed encoding at every bounded level"
scope = (
    "The reduction from ordinary rooted arity k+1 to semi-directed arity k+2 uses "
    "explicit graph hypotheses. Lean recovers ordered chains of lost blocks, lifts cards, "
    "glues restrictions at splits, bounds reticulation permutations and aligns sides. "
    "The all-level implication uses low-rank trinet encoding and the generator readout laws."
)


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    statements = [
        {"lean": "OutgroupRestriction." + name, "source": source,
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
        "classification": {"arxiv": ["q-bio.PE", "math.CO"],
                           "msc2020": ["92D15", "05C90", "05C85"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": "Encoding level-3 semi-directed phylogenetic networks by quarnets and quinnets",
             "authors": ["Niels Holtgrefe", "Katharina T. Huber", "Leo van Iersel", "Vincent Moulton"],
             "id": "arXiv:2610.07855v1", "type": "preprint",
             "location": "Sections 2 and 3, Figure 7, Section 5 on p. 15",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Trinets encode tree-child and level-2 phylogenetic networks",
             "authors": ["Leo van Iersel", "Vincent Moulton"],
             "id": "doi:10.1007/s00285-013-0683-5", "type": "paper",
             "location": "Theorem 1, Corollary 2 and discussion of redundant blocks",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Rooted binary level-3 phylogenetic networks are encoded by quarnets",
             "authors": ["Leonie Nipius"], "type": "thesis",
             "id": "https://repository.tudelft.nl/file/File_7d7a36c2-10ed-4d74-a194-7e8d547c39e3",
             "location": "TU Delft thesis, Definition 6.2 and Corollary 6.5",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean elaboration, proof dependency audit, directed and mixed restriction "
            "calculations, generator enumeration and terminal profile checks."
        )}]},
        "status": {"scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"]},
        "review": {"status": "agent-reviewed", "notes": (
            "The pinned Lake build and declaration audit cover the library and Solution. "
            "The graph implementation compares mixed restrictions with ordinary rooted deletions."
        )},
        "fidelity": {"divergences": (
            "The transfer is a conditional theorem on restriction families. The graph interpretation "
            "of the input laws is in the manuscript. These laws concern nested restriction, "
            "normalization, eligibility, cut detection and grafting, the deletion structure of simple "
            "pieces, terminal profiles, reverse topological choices and observations of marked "
            "generators and trinet comparisons. Ordinary rooted encoding is a premise of "
            "general_transfer. The theorem all_levels derives that premise from SimpleInput. "
            "Level exclusion uses a separate witness hypothesis. Finite certificates compare "
            "specified graphs and reductions."
        )},
        "alignment": {"namespace": "OutgroupRestriction", "statements": statements},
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
