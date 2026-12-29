"""Render or check the statement map and scope in Comparator order."""

import argparse
import json
from pathlib import Path
import re

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/CalibratedDates"
out = palomar / "formalization.yaml"
map_path = root.parent / "docs/theorem-map.tsv"
title = "Network inference from underestimated gene-tree dates"
scope = ("Estimated dated genealogies under systematic compression and a shared geometric loss "
         "per locus with a known step. The results include inversion, epoch integration, a "
         "finite-prior posterior bound and simultaneous confidence sets. Under stated coalescent "
         "pair marginals for a three-species hybridization network with repeated samples and a "
         "known pair clock, the hybrid label, times, inheritance, compression and loss rate are "
         "identifiable with consistency on compact interior domains. An unrestricted unknown "
         "bias prevents universal correction.")


def locations():
    paper = (root.parent / "docs/paper.tex").read_text()
    labels = re.findall(r"\\begin\{(theorem|lemma|proposition|corollary)\}(?:\[.*?\])?\\label\{([^}]+)\}", paper)
    return {label: f"{kind.capitalize()} {i} ({label})"
            for i, (kind, label) in enumerate(labels, 1)}


def declaration_map():
    source = locations()
    audit = (root / "scripts/Audit.lean").read_text()
    route = re.findall(r'\("([\w:]+)", \x60\x60(CalibratedDates\.[\w.]+)\)', audit)
    rows = ["manuscript\tmodule\tproof\tchallenge"]
    targets = json.loads((root / "scripts/targets.json").read_text())
    if len(targets) != len(route):
        raise SystemExit("Audit and target tables differ in length.")
    for (module, name, label, _), (key, proof) in zip(targets, route):
        if key != label or proof.split(".")[-1] != name:
            raise SystemExit(f"Unexpected audit entry {proof} for {label}.")
        rows.append("\t".join((source[label], "CalibratedDates." + module,
                               proof, "CalibratedDatesChallenge." + name)))
    return "\n".join(rows) + "\n"


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    source = locations()
    statements = [
        {"lean": "CalibratedDatesChallenge." + name, "source": source[label],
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
            {"title": "Bayesian Inference of Reticulate Phylogenies under the Multispecies Network Coalescent",
             "authors": ["Dingqiao Wen", "Yun Yu", "Luay Nakhleh"],
             "id": "doi:10.1371/journal.pgen.1006006", "type": "paper",
             "location": "Discussion, pages 11 and 12",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Maximum likelihood inference of reticulate evolutionary histories",
             "authors": ["Yun Yu", "Jianrong Dong", "Kevin J. Liu", "Luay Nakhleh"],
             "id": "doi:10.1073/pnas.1407950111", "type": "paper",
             "location": "Equations 2 to 5",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean, Mathlib, declaration and dependency audits, Comparator, rational epoch recursions, analytical inversion and simulation."
        )}]},
        "status": {"question_status": "Claimed", "result_status": "Claimed",
                   "scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"]},
        "review": {"status": "AI reviewed and Lean verified", "notes": (
            "The library and Solution pass a declaration audit. Comparator checks Challenge "
            "against Solution with the Lean, nanoda and con-ron kernels. The checks "
            "exercise whole-genealogy bin likelihoods, inversion and confidence sets on estimated ages."
        )},
        "fidelity": {"divergences": (
            "Lean proves the integral recursion for strictly decreasing rates. Its interpretation "
            "through forest states and population pooling, and derivation of pair marginals by "
            "ancestral projection, use the network coalescent outside Lean. The kernel checks "
            "start with the stated first-event and marginal laws. The measurement family is "
            "assumed. Python algorithms, simulations and empirical adequacy are outside the kernel."
        )},
        "alignment": {"namespace": "CalibratedDatesChallenge", "statements": statements},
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
