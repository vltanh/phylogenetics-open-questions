"""Render or check the statement map and scope in Comparator order."""

import argparse
import json
from pathlib import Path
import re

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/SparseMasn"
out = palomar / "formalization.yaml"
map_path = root.parent / "docs/theorem-map.tsv"
title = "Subquadratic maximum agreement for level-one phylogenetic networks"
scope = ("For two binary rooted level-one networks with n indexed labels, topological agreement "
         "with suppression admits a deterministic O(n^(5/3)) algorithm returning an optimal tree. "
         "The grammar, separators, side updates, compressed table equations and integer work bound "
         "Q^3 <= 6464^3 n^5 use the gall intersection condition. The sparse support guarantee "
         "uses K pairs sharing a reachable literal and allows logarithmic-height inputs in O(n log^2 n).")


def locations():
    paper = (root.parent / "docs/paper.tex").read_text()
    labels = re.findall(r"\\begin\{(theorem|lemma|proposition|corollary)\}(?:\[.*?\])?\\label\{([^}]+)\}", paper)
    return {label: f"{kind.capitalize()} {i} ({label})"
            for i, (kind, label) in enumerate(labels, 1)}


def declaration_map():
    source = locations()
    audit = (root / "scripts/Audit.lean").read_text()
    route = re.findall(r'\("([\w:]+)", \x60\x60(SparseMasn\.[\w.]+)\)', audit)
    rows = ["manuscript\tmodule\tproof\tchallenge"]
    targets = json.loads((root / "scripts/targets.json").read_text())
    if len(targets) != len(route):
        raise SystemExit("Audit and target tables differ in length.")
    for (module, name, label, _), (key, proof) in zip(targets, route):
        if key != label or proof.split(".")[-1] != name:
            raise SystemExit(f"Unexpected audit entry {proof} for {label}.")
        rows.append("\t".join((source[label], "SparseMasn." + module,
                               proof, "SparseMasnChallenge." + name)))
    return "\n".join(rows) + "\n"


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    source = locations()
    statements = [
        {"lean": "SparseMasnChallenge." + name, "source": source[label],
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
            {"title": "Computing the Maximum Agreement of Phylogenetic Networks",
             "authors": ["Charles Choy", "Jesper Jansson", "Kunihiko Sadakane", "Wing-Kin Sung"],
             "id": "doi:10.1016/j.entcs.2003.12.009", "type": "paper",
             "location": "Lemma 3.1, Theorem 3.4 and Section 5, page 146",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "The maximum agreement of two nested phylogenetic networks",
             "authors": ["Jesper Jansson", "Wing-Kin Sung"],
             "id": "https://www.df.lth.se/~jj/Publications/nested12_NTTCS2008_corrected.pdf",
             "type": "paper", "location": "Section 1.1 and Lemma 9",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean, Mathlib, Comparator, declaration and dependency audits, exhaustive switchings "
            "and independent comparison with the full recurrence."
        )}]},
        "status": {"question_status": "Claimed", "result_status": "Claimed",
                   "scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"]},
        "review": {"status": "AI reviewed and Lean verified", "notes": (
            "The library and Solution pass declaration-level axiom checks. Fresh Comparator exports "
            "pass Lean, NanoDa and verified Con-Ron. The executable checks cover direct arms, "
            "shared cycle endpoints, long galls, crossed matches and omitted cells."
        )},
        "fidelity": {"divergences": (
            "The agreement objective permits suppression after deleting edges. The direct-subgraph "
            "interpretation is a different problem. Lean starts with switched displays, the strict cycle "
            "condition or a gall intersection condition implied by block level one. The reduction from "
            "subnetworks, block interpretation, word-RAM accounting, executable implementation, "
            "interleaving and padding unequal label sets are outside the kernel."
        )},
        "alignment": {"namespace": "SparseMasnChallenge", "statements": statements},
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
