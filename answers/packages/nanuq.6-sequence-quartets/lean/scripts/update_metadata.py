"""Render or check the statement map and scope in Comparator order."""

import argparse
import json
from pathlib import Path
import re

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/SequenceQuartets"
out = palomar / "formalization.yaml"
map_path = root.parent / "docs/theorem-map.tsv"
title = "Inferring NANUQ quartets from aligned sequences with finite-sample guarantees"
scope = ("Binary level-one networks with at least four taxa. Rooted pair supports determine the "
         "NANUQ quartet calls and give its complete frontier guarantee. The sequence estimator uses "
         "independent aligned blocks with explicit population frequency constraints. It gives simultaneous "
         "quartet coverage under weak constraints and consistency under strict separation. A polarized "
         "single-change model with known asymmetric reading errors yields direct signal identities, "
         "finite-sample bounds and consistency. The quartet distance is retained.")


def locations():
    paper = (root.parent / "docs/paper.tex").read_text()
    labels = re.findall(r"\\begin\{(theorem|lemma|proposition|corollary)\}(?:\[.*?\])?\\label\{([^}]+)\}", paper)
    return {label: f"{kind.capitalize()} {i} ({label})"
            for i, (kind, label) in enumerate(labels, 1)}


def declaration_map():
    source = locations()
    audit = (root / "scripts/Audit.lean").read_text()
    route = re.findall(r'\("([\w:]+)", \x60\x60(SequenceQuartets\.[\w.]+)\)', audit)
    rows = ["manuscript\tmodule\tproof\tchallenge"]
    targets = json.loads((root / "scripts/targets.json").read_text())
    if len(targets) != len(route):
        raise SystemExit("Audit and target tables differ in length.")
    for (module, name, label, _), (key, proof) in zip(targets, route):
        if key != label or proof.split(".")[-1] != name:
            raise SystemExit(f"Unexpected audit entry {proof} for {label}.")
        rows.append("\t".join((source[label], "SequenceQuartets." + module,
                               proof, "SequenceQuartetsChallenge." + name)))
    return "\n".join(rows) + "\n"


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    source = locations()
    statements = [
        {"lean": "SequenceQuartetsChallenge." + name, "source": source[label],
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
        "classification": {"arxiv": ["q-bio.PE", "math.ST"],
                           "msc2020": ["92D15", "62F12"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": "NANUQ: a method for inferring species networks from gene trees under the coalescent model",
             "authors": ["Elizabeth S. Allman", "Hector Baños", "John A. Rhodes"],
             "id": "doi:10.1186/s13015-019-0159-2", "type": "paper",
             "location": "Definitions 20 and 22, Corollary 24, Theorem 34 and Variants of NANUQ",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Identifiability of species network topologies from genomic sequences using the logDet distance",
             "authors": ["Elizabeth S. Allman", "Hector Baños", "John A. Rhodes"],
             "id": "doi:10.1007/s00285-022-01734-2", "type": "paper",
             "location": "Propositions 1 to 5, Lemma 14, Theorem 1 and Section 7",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean, Mathlib, declaration and dependency audits, Comparator, parent-choice enumeration and rational probability checks."
        )}]},
        "status": {"question_status": "Claimed", "result_status": "Claimed",
                   "scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"]},
        "review": {"status": "AI reviewed and Lean verified", "notes": (
            "The library and Solution pass a declaration audit. Comparator checks Challenge "
            "against Solution with the Lean, nanoda and con-ron kernels. The checks "
            "exercise displayed clusters, confidence sets, aligned tables and asymmetric channel mixtures."
        )},
        "fidelity": {"divergences": (
            "Population pair constraints and sampling laws are explicit hypotheses. "
            "The interpretation under the ultrametric coalescent and its genericity argument "
            "use external literature. Lean derives the marker signal directly from its full "
            "column law and uses the imported NANUQ graph theorems. Costs, examples and "
            "the rational implementation are outside the kernel."
        )},
        "alignment": {"namespace": "SequenceQuartetsChallenge", "statements": statements},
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
