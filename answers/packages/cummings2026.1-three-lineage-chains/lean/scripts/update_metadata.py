#!/usr/bin/env python3
"""Build the v0.4 proof alignment in Comparator order."""
import argparse
import json
from pathlib import Path

import yaml


root = Path(__file__).resolve().parents[1]
target_file = root / "scripts/targets.json"
config_path = root / "palomar/TwoCycleChains/comparator.json"
out = root / "formalization.yaml"
title = "Exact quintet substitution for serial 2-cycles in level-1 networks"
scope = (
    "Finite rooted-forest compression, half-inheritance inversion, order sensitivity, "
    "the affine response signature and its recovery from finite probe statistics, "
    "positive ordinary-edge mimics and local absorption of extra cycles on a dense "
    "open regular locus. Projection on a known stem, separation by distinct outside "
    "responses and local ambiguity when those responses cannot separate the slopes."
)


def metadata():
    cfg = json.loads(config_path.read_text())
    statements = [
        {"lean": "TwoCycleChainsChallenge." + name,
         "source": source, "module": cfg["solution_module"], "status": "lean-verified"}
        for _, name, source in json.loads(target_file.read_text())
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
        "classification": {"arxiv": ["q-bio.PE", "math.PR"],
                           "msc2020": ["92D15", "60J70", "05C90"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../docs/paper.pdf",
             "relationship": "formalizes", "note": scope},
            {"title": "Identifiability of phylogenetic networks and quintet concordance factors",
             "authors": ["Joseph Cummings", "Maize Curiel", "Bryan Currie", "Bryson Kagy",
                         "Udani Ranasinghe", "John A. Rhodes"],
             "id": "arXiv:2608.03544", "type": "preprint",
             "location": "Sections 2.2, 3, 4 p. 14 and 5 p. 22",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Identifiability of Level-1 Species Networks from Gene Tree Quartets",
             "authors": ["Elizabeth S. Allman", "Hector Baños", "Marina Garrote-Lopez",
                         "John A. Rhodes"],
             "id": "doi:10.1007/s11538-024-01339-4", "type": "paper", "location": "Lemma 4",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean elaboration, exact rational merger enumeration, independent polynomial "
            "differentiation, declaration and dependency audits, local Comparator replay."
        )}]},
        "status": {"scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"]},
        "review": {"status": "agent-reviewed", "notes": (
            "Local Comparator replay passed with Lean, NanoDa and verified Con-Ron. "
            "The declaration audit checks the proof library and Solution. "
            "Exact labeled-forest calculations test the finite response formulas."
        )},
        "fidelity": {"divergences": (
            "Lean starts from finite edge tables and independent-parent routing. "
            "The manuscript supplies the continuous-time derivation, symmetry reduction in "
            "general surrounding networks, and interpretation of the finite probe statistics "
            "on a labeled caterpillar and the general fixed-stem event coefficients."
        )},
        "alignment": {"namespace": "TwoCycleChainsChallenge", "statements": statements},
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
