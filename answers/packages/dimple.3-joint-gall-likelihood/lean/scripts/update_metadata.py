#!/usr/bin/env python3
"""Write or check the proof alignment in Comparator order."""
from pathlib import Path
import argparse
import json

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/JointGall"
out = palomar / "formalization.yaml"
title = "Joint inference of a rooted backbone and reticulation structure by triplet likelihood"
scope = (
    "Joint optimization of rooted network topology, switching and inheritance. "
    "The formalization covers gall score recurrences, exact critical inheritance "
    "values, finite-length error bounds, directed assembly, switchings, "
    "normalization and stability of routed coalescent triplet scores."
)


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    statements = [
        {"lean": "JointGallDraft." + name, "source": source,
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
        "classification": {"arxiv": ["q-bio.PE", "math.CO", "cs.DS"],
                           "msc2020": ["05C85", "62F10", "92D15"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": ("DIMPLE: A Tree-Guided Divide-and-Conquer Framework for "
                       "ILS-Aware Phylogenetic Network Inference on Large-Scale Data"),
             "authors": ["Ziyun Guang", "Nicolae Sapoval", "Zhi Yan", "Mark Kessler", "Luay Nakhleh"],
             "id": "doi:10.64898/2026.10.12.758494", "type": "preprint",
             "location": "Sections 2.4.2 and 5, Appendix B.2",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "A maximum pseudo-likelihood approach for phylogenetic networks",
             "authors": ["Yun Yu", "Luay Nakhleh"],
             "id": "doi:10.1186/1471-2164-16-S10-S10", "type": "paper",
             "location": "Methods, rooted triple likelihood",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": ("PhyloCoalSimulations: A Simulator for Network Multispecies Coalescent "
                       "Models, Including a New Extension for the Inheritance of Gene Flow"),
             "authors": ["John Fogg", "Elizabeth S. Allman", "Cécile Ané"],
             "id": "doi:10.1093/sysbio/syad030", "type": "paper",
             "location": "Independent inheritance model",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean elaboration, route and axiom audits, topology enumeration, "
            "path enumeration and exact polynomial likelihood comparisons."
        )}]},
        "status": {"scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"]},
        "review": {"status": "agent-reviewed", "notes": (
            "Lake and an all-module axiom audit check the proof library and Solution. "
            "Executable checks exercise switchings, gall optima and coalescent likelihoods."
        )},
        "fidelity": {"divergences": (
            "The arm recurrence uses nonnegative factor tables. The graph proof uses "
            "parent sets, layer ranks and prescribed degrees. The encounter recursion "
            "takes the routed edge lists as inputs. The biological interpretation, "
            "translation to these lists, local pattern compilation, complexity, "
            "enumeration of the witness, calculus of the curvature bound, exact "
            "polynomial sign test and software remain manuscript arguments or tests."
        )},
        "alignment": {"namespace": "JointGallDraft", "statements": statements},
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
