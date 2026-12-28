#!/usr/bin/env python3
"""Write or check the proof alignment in Comparator order."""
from pathlib import Path
import argparse
import json

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/CoopVerify"
out = palomar / "formalization.yaml"
title = "Verifying minimum-face realizations of circular split metrics"
scope = (
    "Fixed-order COOP optimality with nonnegative lengths. The paper gives an exact "
    "algorithm parameterized by bounded-face count, a quadratic reduction of the support, coNP membership, an event-graph "
    "test through two faces and a nine-taxon example optimal even without planarity. "
    "Unrestricted polynomial verification and coNP-hardness remain open."
)


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    statements = [
        {"lean": "CoopVerify." + name, "source": source,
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
                           "msc2020": ["05C10", "05C85", "92D15"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": "Optimizing phylogenetic networks for circular split systems",
             "authors": ["Paul Phipps", "Sergey Bereg"],
             "id": "doi:10.1109/TCBB.2011.109", "type": "article",
             "location": "Sections 1, 2 and 6, p. 546",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Multicommodity flows in planar graphs",
             "authors": ["H. Okamura", "P. D. Seymour"],
             "id": "doi:10.1016/S0095-8956(81)80012-3", "type": "article",
             "location": "Fractional routing under the cut condition",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Paths and Intersections: Repelling Pairs",
             "authors": ["Yu Chen", "Pavlo Pylyavskyy", "Zihan Tan"],
             "id": "arXiv:2607.02883v2", "type": "preprint",
             "location": "Sections 1 and 2",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Algorithm A2 can realize a circular split metric with excess faces",
             "authors": ["The-Anh Vu-Le"], "type": "draft",
             "id": "https://github.com/vltanh/phylogenetics-open-questions/pull/1908",
             "location": "The split data and comparison graph",
             "relationship": "background"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean graph and finite routing proofs, exact kernel checks of numerical "
            "witnesses, proof dependency comparison and an all-module axiom audit."
        )}]},
        "status": {"question_status": "Partial", "result_status": "Partial", "scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"],
                   "main_results": [
                       {"declaration": name, "file": "palomar/CoopVerify/Solution.lean",
                        "sorry_count": 0, "comparator_config": "palomar/CoopVerify/comparator.json"}
                       for name in cfg["theorem_names"]
                   ]},
        "review": {"status": "AI reviewed and Lean verified", "notes": (
            "The concrete optimum and graph lower bound are Lean theorems. The "
            "proof map identifies the geometric and algorithmic arguments in prose. "
            "Independent checks use integral certificates, support enumeration, "
            "uncompressed placements and direct path search."
        )},
        "fidelity": {"divergences": (
            "Fractional routing, planar crossing behavior, ordered runs, sector "
            "placements and sample coverage are explicit inputs to the corresponding "
            "formal criteria. Disk duality, the Okamura-Seymour existence theorem, "
            "disk surgery for ordered copies, complexity bounds and Python code are outside Lean."
        )},
        "alignment": {"namespace": "CoopVerify", "statements": statements},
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
