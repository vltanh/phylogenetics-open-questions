"""Render or check the statement map and scope in Comparator order."""

import argparse
import json
from pathlib import Path
import re

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/AggregateSplits"
out = palomar / "formalization.yaml"
map_path = root.parent / "docs/theorem-map.tsv"
title = "Testing incompatible phylogenetic signal with bounded sites and circular split scores"
scope = "For independent bounded sites, simultaneous error control gives an adaptive quartet test and confidence intervals in every order representing the population distance. A separate additive split score experiment gives exact worst-case calibration. Under independent Gaussian noise a cubic triangulation algorithm detects dense signals at scale 1/n and separates its power from the calibrated incompatible-pair rule. No bootstrap approximation or coverage guarantee for refitted NeighborNet weights is assumed."


def locations():
    paper = (root.parent / "docs/paper.tex").read_text()
    labels = re.findall(r"\\begin\{(theorem|lemma|proposition|corollary)\}(?:\[.*?\])?\\label\{([^}]+)\}", paper)
    return {label: f"{kind.capitalize()} {i} ({label})"
            for i, (kind, label) in enumerate(labels, 1)}


def declaration_map():
    source = locations()
    audit = (root / "scripts/Audit.lean").read_text()
    route = re.findall(r'\("([\w:]+)", \x60\x60(AggregateSplits\.[\w.]+)\)', audit)
    rows = ["manuscript\tmodule\tproof\tchallenge"]
    targets = json.loads((root / "scripts/targets.json").read_text())
    if len(targets) != len(route):
        raise SystemExit("Audit and target tables differ in length.")
    for (module, name, label, _), (key, proof) in zip(targets, route):
        if key != label or proof.split(".")[-1] != name:
            raise SystemExit(f"Unexpected audit entry {proof} for {label}.")
        rows.append("\t".join((source[label], "AggregateSplits." + module,
                               proof, "AggregateSplitsTarget." + name)))
    return "\n".join(rows) + "\n"


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    source = locations()
    statements = [
        {"lean": "AggregateSplitsTarget." + name, "source": source[label],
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
                           "msc2020": ["92D15", "62F03"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": "Application of phylogenetic networks in evolutionary studies",
             "authors": ["Daniel H. Huson", "David Bryant"],
             "id": "doi:10.1093/molbev/msj030", "type": "paper",
             "location": "Pages 254, 257 to 258, 263 and Appendix on page 265",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "NeighborNet: improved algorithms and implementation",
             "authors": ["David Bryant", "Daniel H. Huson"],
             "id": "doi:10.3389/fbinf.2023.1178600", "type": "paper",
             "location": "Section 4.1.1",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean, Mathlib, declaration and dependency audits, Comparator, exact enumeration and numerical calibration checks."
        )}]},
        "status": {"question_status": "Claimed", "result_status": "Claimed",
                   "scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"]},
        "review": {"status": "AI reviewed and Lean verified", "notes": (
            "The library and Solution pass a declaration audit. Comparator checks Challenge "
            "against Solution with the Lean, nanoda and con-ron kernels. The checks "
            "exercise the triangulation algorithm, confidence membership, site witnesses and power bounds."
        )},
        "fidelity": {"divergences": (
            "Lean proves the probability and algebraic results under specified sampling laws. "
            "Scientific model interpretation, costs, software, illustration and recommendations "
            "on how to select a sampling law are outside the kernel."
        )},
        "alignment": {"namespace": "AggregateSplitsTarget", "statements": statements},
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
