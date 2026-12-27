#!/usr/bin/env python3
"""Write or check the proof alignment in Comparator order."""
from pathlib import Path
import argparse
import json

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/GallCoverage"
out = palomar / "formalization.yaml"
title = "Which selected subnetworks identify a rooted network?"
scope = (
    "Hereditary coverage with auxiliary information, gall identification in arm words, "
    "guide reconstruction from path equations, generator symmetries and sharp width "
    "criteria under the specified incidence and restriction hypotheses, linear lower bounds from explicit deletion isomorphisms, rooted triple "
    "law signals, weighted reachability, disjoint capacity schedules and ambiguities of cleaned seed words."
)


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    statements = [
        {"lean": "GallCoverageDraft." + name, "source": source,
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
                           "msc2020": ["05C85", "05C15", "92D15"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": ("DIMPLE: A Tree-Guided Divide-and-Conquer Framework for "
                       "ILS-Aware Phylogenetic Network Inference on Large-Scale Data"),
             "authors": ["Ziyun Guang", "Nicolae Sapoval", "Zhi Yan", "Mark Kessler", "Luay Nakhleh"],
             "id": "doi:10.64898/2026.10.12.758494", "type": "preprint",
             "location": "Sections 2.1, 2.3, 2.4.1 and 5, Algorithm S2",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Trinets encode orchard phylogenetic networks",
             "authors": ["Charles Semple", "Gerry Toft"],
             "id": "doi:10.1007/s00285-021-01654-7", "type": "paper",
             "location": "Section 1, Theorem 1.3 and Lemmas 2.1 and 2.2",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Trinets encode tree-child and level-2 phylogenetic networks",
             "authors": ["Leo van Iersel", "Vincent Moulton"],
             "id": "doi:10.1007/s00285-013-0683-5", "type": "paper",
             "location": "Theorem 1, Corollary 1 and Theorem 4",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "An algorithm for reconstructing level-2 phylogenetic networks from trinets",
             "authors": ["Leo van Iersel", "Sjors Kole", "Vincent Moulton", "Leonie Nipius"],
             "id": "doi:10.1016/j.ipl.2022.106300", "type": "paper",
             "location": "Definition 2, Figure 1, Algorithm 1 and Theorem 3",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Encoding level-k phylogenetic networks",
             "authors": ["F. J. A. Janisse"], "type": "thesis",
             "id": "https://repository.tudelft.nl/record/uuid:11939b58-b834-4073-8de8-b61d9a5f9a81",
             "location": "Abstract", "relationship": "background",
             "author_endorsement": "not-contacted"},
            {"title": "How much information is needed to infer reticulate evolutionary histories?",
             "authors": ["Katharina T. Huber", "Leo van Iersel", "Vincent Moulton", "Taoyang Wu"],
             "id": "doi:10.1093/sysbio/syu076", "type": "paper",
             "location": "Theorem 2", "relationship": "background",
             "author_endorsement": "not-contacted"},
            {"title": "Beyond level-1: Identifiability of a class of galled tree-child networks",
             "authors": ["Elizabeth S. Allman", "Cécile Ané", "Hector Baños", "John A. Rhodes"],
             "id": "doi:10.1007/s11538-025-01545-8", "type": "paper",
             "location": "Independent inheritance model", "relationship": "background",
             "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean elaboration, route and axiom audits, direct rooted DAG restrictions, "
            "generator enumeration and exact rational gene-tree laws."
        )}]},
        "status": {"scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"],
                   "main_results": [
                       {"declaration": name, "file": "palomar/GallCoverage/Solution.lean",
                        "sorry_count": 0, "comparator_config": "palomar/GallCoverage/comparator.json"}
                       for name in cfg["theorem_names"]
                   ]},
        "review": {"status": "agent-reviewed", "notes": (
            "Lake and an all-module axiom audit check the proof library and Solution. "
            "Executable checks exercise local masks, hidden words, symmetry bounds, "
            "critical pairs, exact signals and schedules."
        )},
        "fidelity": {"divergences": (
            "The DAG interpretation of the path equations and the construction of the "
            "generator action, incidence lists, encounter paths, exposure and marked "
            "position tests are manuscript arguments. The abstract threshold theorem "
            "takes projection, width, reduction to simple tables and grafting as inputs. "
            "The chain graphs have explicit edge relations in Lean. Their blob structure, "
            "the suppression giving the deletion relations, inclusion in the simple table, "
            "the remaining graph encodings, seed utility semantics, coalescent derivations, external results, "
            "probability and complexity analyses and Python checks are outside Lean."
        )},
        "alignment": {"namespace": "GallCoverageDraft", "statements": statements},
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
