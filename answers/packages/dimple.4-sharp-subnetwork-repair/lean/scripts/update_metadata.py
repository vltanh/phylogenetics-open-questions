#!/usr/bin/env python3
"""Write or check the proof alignment in Comparator order."""
from pathlib import Path
import argparse
import json

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/SubnetworkRepair"
out = palomar / "formalization.yaml"
title = "Sharp correction bounds for selected rooted subnetworks"
scope = (
    "Sharp uniform repair of indexed subnetwork observations by maximum retention "
    "with event provenance and score tie breaking. The formalization covers binary "
    "graph size, joint provenance constraints, erasures, weighted ambiguity, "
    "trinet voting and the simple gall specialization in arm order coordinates."
)


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    statements = [
        {"lean": "SubnetworkRepairDraft." + name, "source": source,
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
        "classification": {"arxiv": ["q-bio.PE", "math.CO", "cs.IT"],
                           "msc2020": ["05C85", "94B60", "92D15"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": ("DIMPLE: A Tree-Guided Divide-and-Conquer Framework for "
                       "ILS-Aware Phylogenetic Network Inference on Large-Scale Data"),
             "authors": ["Ziyun Guang", "Nicolae Sapoval", "Zhi Yan", "Mark Kessler", "Luay Nakhleh"],
             "id": "doi:10.64898/2026.10.12.758494", "type": "preprint",
             "location": "Sections 2.1, 2.3, 2.4.2 and 5",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Trinets encode orchard phylogenetic networks",
             "authors": ["Charles Semple", "Gerry Toft"],
             "id": "doi:10.1007/s00285-021-01654-7", "type": "paper",
             "location": "Section 1, Theorem 1.3 and Lemmas 2.1 and 2.2",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Trinets encode tree-child and level-2 phylogenetic networks",
             "authors": ["Leo van Iersel", "Vincent Moulton"],
             "id": "doi:10.1007/s00285-013-0683-5", "type": "paper",
             "location": "Corollary 1",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "An algorithm for reconstructing level-2 phylogenetic networks from trinets",
             "authors": ["Leo van Iersel", "Sjors Kole", "Vincent Moulton", "Leonie Nipius"],
             "id": "doi:10.1016/j.ipl.2022.106300", "type": "paper",
             "location": "Definition 2, Algorithm 1 and Theorem 3",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean elaboration, route and axiom audits, profile enumeration, "
            "adversarial observations and direct rooted DAG restrictions."
        )}]},
        "status": {"scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"]},
        "review": {"status": "agent-reviewed", "notes": (
            "Lake and an all-module axiom audit check the proof library and Solution. "
            "Executable checks exercise exact retention, event survival and gall revision."
        )},
        "fidelity": {"divergences": (
            "The candidate type excludes duplicated events. The event correspondence, "
            "legal records, restrictions and scores are inputs. Score comparisons refine "
            "the conditional tie rule in DIMPLE Definition 4. The gall model uses an arm "
            "relation with marker, order and rooted predicates. Its path interpretation, "
            "general path transitivity, external trinet algorithms, catalogue generation, "
            "likelihood optimization and executable tests lie outside the Lean proof."
        )},
        "alignment": {"namespace": "SubnetworkRepairDraft", "statements": statements},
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
