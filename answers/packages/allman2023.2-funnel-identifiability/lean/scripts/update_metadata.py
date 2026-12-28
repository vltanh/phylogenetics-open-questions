#!/usr/bin/env python3
"""Write or check the proof alignment in Comparator order."""
from pathlib import Path
import argparse
import json

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/FunnelLaws"
out = palomar / "formalization.yaml"
title = "What quartet concordance factors and coalescence times identify in a reticulation funnel"
scope = (
    "On a fixed rooted backbone with a single lineage from the hybrid taxon, "
    "quartet concordance factors determine exactly the same routing summary as "
    "the entire unranked rooted gene-tree law. Every positive level occurs in a "
    "common law. Calibrated pairwise coalescence times recover the weighted "
    "attachment sites by second differences, with a separation-dependent error bound."
)


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    statements = [
        {"lean": "FunnelLawsChallenge." + name, "source": source,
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
        "classification": {"arxiv": ["q-bio.PE", "math.PR", "math.ST"],
                           "msc2020": ["60J28", "62H05", "92D15"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": "The tree of blobs of a species network: identifiability under the coalescent",
             "authors": ["Elizabeth S. Allman", "Hector Baños", "Jonathan D. Mitchell", "John A. Rhodes"],
             "id": "doi:10.1007/s00285-022-01838-9", "type": "article",
             "location": "Section 1, pp. 3 to 4",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Identifying circular orders for blobs in phylogenetic networks",
             "authors": ["John A. Rhodes", "Hector Baños", "Jingcheng Xu", "Cécile Ané"],
             "id": "doi:10.1016/j.aam.2024.102804", "type": "article",
             "location": "Introduction, Proposition 7.5, equation (7) and Section 7.3",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean proofs by finite summation, algebraic inversion and induction "
            "on support size. The local audit inspects all library "
            "and Solution declarations and compares proof dependencies with the paper."
        )}]},
        "status": {"question_status": "Claimed", "result_status": "Claimed",
                   "scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"],
                   "main_results": [
                       {"declaration": name, "file": "palomar/FunnelLaws/Solution.lean",
                        "sorry_count": 0, "comparator_config": "palomar/FunnelLaws/comparator.json"}
                       for name in cfg["theorem_names"]
                   ]},
        "review": {"status": "AI reviewed and Lean verified", "notes": (
            "The quartet order follows Proposition 7.5. Exact enumeration checks "
            "rooted gene trees and induced splits, binary realizations, clock ages, "
            "inheritance probabilities and recovery from pairwise times."
        )},
        "fidelity": {"divergences": (
            "Lean proves the finite mixture identities, inversion, support construction, "
            "decision identity and transformed time results. The coalescent derivation "
            "of the conditional laws, graph realization, interpretation of the clock "
            "and extension to independent loci are manuscript arguments."
        )},
        "alignment": {"namespace": "FunnelLawsChallenge", "statements": statements},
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
