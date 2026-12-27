#!/usr/bin/env python3
"""Render or check source alignment and theorem scope in Comparator order."""

import argparse
import json
from pathlib import Path

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/QuartetBlob"
out = palomar / "formalization.yaml"
title = "Quartet reconstruction and inference limits for outer-labeled planar galled bloblets"
scope = (
    "For triangulated polygons with optional hybrid positions, Lean constructs the binary "
    "dual tree, recovers circular adjacency from its displayed quartet support and proves "
    "exact recognition with minimum hybrid number at a fixed indexing. It proves the "
    "cycle and theta split identities, common switched splits for arbitrary sets of "
    "hybrid leaves containing a fixed taxon, a finite-sample classification bound and "
    "a lower bound from rare choices on cycles. For displayed trees, the proofs bound missing-support risk by split coverage and construct an independent family of diagonal flips giving a matching lower rate for randomized estimators."
)


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    statements = [
        {"lean": "QuartetBlobDraft." + name, "source": source,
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
        "classification": {"arxiv": ["math.CO", "q-bio.PE"],
                           "msc2020": ["92D15", "05C85", "62F12"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": "The tree of blobs of a species network: identifiability under the coalescent",
             "authors": ["Elizabeth S. Allman", "Hector Baños", "Jonathan D. Mitchell", "John A. Rhodes"],
             "id": "doi:10.1007/s00285-022-01838-9", "type": "paper",
             "location": "Section 1, pp. 3–4",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Distinguishing Phylogenetic Level-2 Networks with Quartets and "
                      "Inter-Taxon Quartet Distances",
             "authors": ["Niels Holtgrefe", "Elizabeth S. Allman", "Hector Baños", "Leo van Iersel",
                         "Vincent Moulton", "John A. Rhodes", "Kristina Wicke"],
             "id": "doi:10.1007/s11538-025-01549-4", "type": "paper",
             "location": "Definitions 2.1–2.5, Proposition 5.4, Theorem 5.5 and Section 6",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Identifying circular orders for blobs in phylogenetic networks",
             "authors": ["John A. Rhodes", "Hector Baños", "Jingcheng Xu", "Cécile Ané"],
             "id": "doi:10.1016/j.aam.2024.102804", "type": "paper",
             "location": "Lemma 5.1, Theorem 5.3, Propositions 6.5 and 7.5",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Beyond Level-1: Identifiability of a Class of Galled Tree-Child Networks",
             "authors": ["Elizabeth S. Allman", "Cécile Ané", "Hector Baños", "John A. Rhodes"],
             "id": "doi:10.1007/s11538-025-01545-8", "type": "paper",
             "location": "Section 3 and Theorem 5.7",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Encoding level-3 semi-directed phylogenetic networks by quarnets and quinnets",
             "authors": ["Niels Holtgrefe", "Katharina T. Huber", "Leo van Iersel", "Vincent Moulton"],
             "id": "arXiv:2610.07855", "type": "preprint",
             "location": "Theorem 4.5",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean, Mathlib, declaration and dependency audits, Comparator, and Python graph checks."
        )}]},
        "status": {"question_status": "Claimed", "result_status": "Claimed", "scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"]},
        "review": {"status": "AI reviewed and Lean verified", "notes": (
            "The library and Solution pass the declaration audit. Comparator checks the theorem "
            "statements against Challenge. Independent switching and distance computations "
            "exercise the implementation and supply gene-tree sampling experiments."
        )},
        "fidelity": {"divergences": (
            "The formal graph is the expanded tree with selected copies of taxa. The proof "
            "that exactly the stated semidirected bloblets admit this encoding, traversal "
            "of the recovered adjacency cycle, global minimization across rotations and "
            "reversals, and implementation costs are manuscript arguments. The risk bound "
            "concerns entries above the population minimum. Its interpretation under "
            "gene-tree models uses the cited population result. The consistency limit "
            "and numerical experiments lie outside Lean. The cardinality, coverage and erasure bounds are formal. The probability assignment to hybrids, the sampling interpretation and the logarithmic inversion are in the paper."
        )},
        "alignment": {"namespace": "QuartetBlobDraft", "statements": statements},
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
