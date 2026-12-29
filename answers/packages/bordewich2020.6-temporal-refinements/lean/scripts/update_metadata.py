"""Render or check the statement map and scope in Comparator order."""

import argparse
import json
from pathlib import Path
import re

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/TemporalRefinement"
out = palomar / "formalization.yaml"
map_path = root.parent / "docs/theorem-map.tsv"
title = "Temporal hybridization of nonbinary trees parameterized by rank"
scope = ("For rooted trees on a common label set, rank alone suffices to find a minimum temporal "
         "tree-child network within budget or certify infeasibility. Rank counts binary reticulations "
         "or sums excess indegrees. The graph construction, finite search and bound "
         "(n+1)^3 (k+2)^(22(k+1)) on search nodes plus sweep fuel hold for arbitrary input degrees "
         "and arbitrary nonempty finite profiles.")


def locations():
    paper = (root.parent / "docs/paper.tex").read_text()
    labels = re.findall(r"\\begin\{(theorem|lemma|proposition|corollary)\}(?:\[.*?\])?\\label\{([^}]+)\}", paper)
    return {label: f"{kind.capitalize()} {i} ({label})"
            for i, (kind, label) in enumerate(labels, 1)}


def declaration_map():
    source = locations()
    audit = (root / "scripts/Audit.lean").read_text()
    route = re.findall(r'\("([\w:]+)", \x60\x60(TemporalRefinement\.[\w.]+)\)', audit)
    rows = ["manuscript\tmodule\tproof\tchallenge"]
    targets = json.loads((root / "scripts/targets.json").read_text())
    if len(targets) != len(route):
        raise SystemExit("Audit and target tables differ in length.")
    for (module, name, label, _), (key, proof) in zip(targets, route):
        if key != label or proof.split(".")[-1] != name:
            raise SystemExit(f"Unexpected audit entry {proof} for {label}.")
        rows.append("\t".join((source[label], "TemporalRefinement." + module,
                               proof, "TemporalRefinementChallenge." + name)))
    return "\n".join(rows) + "\n"


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    source = locations()
    statements = [
        {"lean": "TemporalRefinementChallenge." + name, "source": source[label],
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
        "classification": {"arxiv": ["q-bio.PE", "cs.DS"],
                           "msc2020": ["92D15", "05C85"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": "Algorithms and Complexity in Phylogenetics",
             "id": "doi:10.4230/DagRep.9.10.134", "type": "paper",
             "location": "Section 4.5 and Section 5.1, items 5 and 10, page 150",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "New FPT Algorithms for Finding the Temporal Hybridization Number "
                      "for Sets of Phylogenetic Trees",
             "id": "doi:10.1007/s00453-022-00946-8", "type": "paper",
             "location": "Section 2.2, Theorem 3.19, Lemmas 5.6, 5.7 and 5.14, conclusion",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Kernelizations for the hybridization number problem on multiple nonbinary trees",
             "id": "doi:10.1016/j.jcss.2016.03.006", "type": "paper",
             "location": "General hybridization without the temporal tree-child constraint",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean, Mathlib, Comparator, declaration and dependency audits, exhaustive switchings "
            "and comparison with direct enumeration of picking sequences."
        )}]},
        "status": {"question_status": "Claimed", "result_status": "Claimed",
                   "scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"]},
        "review": {"status": "AI reviewed and Lean verified", "notes": (
            "The library and Solution pass declaration-level axiom checks. Fresh Comparator exports "
            "pass Lean, NanoDa and verified Con-Ron. Direct search comparisons and "
            "exhaustive switching checks cover both indegree conventions."
        )},
        "fidelity": {"divergences": (
            "Lean uses binary tree vertices and soft display by cluster inclusion. The normalization "
            "of higher tree outdegrees, bit-level implementation and Python program are outside the "
            "kernel. The one-tape corollaries explicitly assume Compiles for the controller. The "
            "search, optimality and charge bounds are independent of that hypothesis."
        )},
        "alignment": {"namespace": "TemporalRefinementChallenge", "statements": statements},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    data = metadata()
    table = declaration_map()
    if args.check:
        if map_path.read_text() != table:
            raise SystemExit("Declaration map differs from the audit.")
        if yaml.safe_load(out.read_text()) != data:
            raise SystemExit("Metadata differs from the declared targets or proof scope.")
    else:
        map_path.write_text(table)
        out.write_text(yaml.safe_dump(data, sort_keys=False, allow_unicode=True, width=100))
