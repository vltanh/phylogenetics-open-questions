"""Render or check the statement map and scope in Comparator order."""

import argparse
import json
from pathlib import Path
import re

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/CoupledQuartets"
out = palomar / "formalization.yaml"
map_path = root.parent / "docs/theorem-map.tsv"
title = "Shared quartet evaluation and distinguishable candidate search beyond level one"
scope = (
    "Quartet pseudolikelihood on rooted acyclic networks of arbitrary level with at most two "
    "parents, under independent or common inheritance. A shared evaluator includes the binary "
    "displayed-tree limit. Coupled compact images classify optimized scores, even on count "
    "tables induced by common gene trees when joint laws exist. The search retains labels at "
    "overlaps and admits certified interval bounds. Exact algebraic decision assumes rational "
    "semialgebraic domains. The result concerns distinguishability by this statistical objective."
)


def locations():
    paper = (root.parent / "docs/paper.tex").read_text()
    labels = re.findall(r"\\begin\{(theorem|lemma|proposition|corollary)\}(?:\[.*?\])?\\label\{([^}]+)\}", paper)
    return {label: f"{kind.capitalize()} {i} ({label})"
            for i, (kind, label) in enumerate(labels, 1)}


def declaration_map():
    source = locations()
    audit = (root / "scripts/Audit.lean").read_text()
    route = re.findall(r'\("([\w:]+)", \x60\x60(CoupledQuartets\.[\w.]+)\)', audit)
    rows = ["manuscript\tmodule\tproof\tchallenge"]
    targets = json.loads((root / "scripts/targets.json").read_text())
    if len(targets) != len(route):
        raise SystemExit("Audit and target tables differ in length.")
    for (module, name, label, _), (key, proof) in zip(targets, route):
        if key != label or proof.split(".")[-1] != name:
            raise SystemExit(f"Unexpected audit entry {proof} for {label}.")
        rows.append("\t".join((source[label], "CoupledQuartets." + module,
                               proof, "CoupledQuartetsChallenge." + name)))
    return "\n".join(rows) + "\n"


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    source = locations()
    statements = [
        {"lean": "CoupledQuartetsChallenge." + name, "source": source[label],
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
        "classification": {"arxiv": ["q-bio.PE", "math.PR", "math.CO"],
                           "msc2020": ["92D15", "62F12", "05C20"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": "Inferring Phylogenetic Networks with Maximum Pseudolikelihood under Incomplete Lineage Sorting",
             "authors": ["Claudia Solís-Lemus", "Cécile Ané"],
             "id": "doi:10.1371/journal.pgen.1005896", "type": "paper",
             "location": "Equation (1) and Discussion on page 16",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Anomalous networks under the multispecies coalescent: theory and prevalence",
             "authors": ["Cécile Ané", "John Fogg", "Elizabeth S. Allman", "Hector Baños", "John A. Rhodes"],
             "id": "doi:10.1007/s00285-024-02050-7", "type": "paper",
             "location": "Section 4 and Algorithm 1",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean, Mathlib, declaration and dependency audits, Comparator and rational probability checks."
        )}]},
        "status": {"question_status": "Claimed", "result_status": "Claimed",
                   "scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"]},
        "review": {"status": "AI reviewed and Lean verified", "notes": (
            "The library and Solution pass a declaration audit. Comparator checks Challenge "
            "against Solution with the Lean, nanoda and con-ron kernels. Rational forest "
            "enumeration, displayed switches, a pinned Julia evaluator and search certificate "
            "replay exercise intersecting cycles under both inheritance laws."
        )},
        "fidelity": {"divergences": (
            "Lean uses pair survival and routing as model primitives. It proves projection from "
            "normalized conditional genealogy completions. Joint count separation assumes a "
            "finite joint readout law, and empirical selection assumes support and convergence. "
            "The continuous-time interpretation, sampling consistency, strong law, complexity, "
            "topology enumeration, real quantifier elimination and implementation details are "
            "manuscript arguments. Lean proves the mathematical interval bounds, convergence "
            "and certificate implication. The Python search uses rational boxes or finite grids."
        )},
        "alignment": {"namespace": "CoupledQuartetsChallenge", "statements": statements},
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
