"""Render or check the statement map and scope in Comparator order."""

import argparse
import json
from pathlib import Path
import re

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/RootedEdgeSupport"
out = palomar / "formalization.yaml"
map_path = root.parent / "docs/theorem-map.tsv"
title = "Root placement and outgroup-free edge support on phylogenetic networks"
scope = (
    "Distances for unsigned and semidirected phylogenetic multigraphs at arbitrary level use "
    "taxon-preserving alignment of internal vertices. A rooted lift charges one unit for distinct "
    "roots with identical projections and controls the response to small topology changes. "
    "Pointed neighborhoods define outgroup-free bootstrap edge equivalence with maximum "
    "one-to-one matching and symmetric fractional support for repeated keys. A marked extended "
    "cut-edge-transfer construction and strict cycle keys specialize to level-one networks."
)


def locations():
    paper = (root.parent / "docs/paper.tex").read_text()
    labels = re.findall(r"\\begin\{(theorem|lemma|proposition|corollary)\}(?:\[.*?\])?\\label\{([^}]+)\}", paper)
    return {label: f"{kind.capitalize()} {i} ({label})"
            for i, (kind, label) in enumerate(labels, 1)}


def declaration_map():
    source = locations()
    audit = (root / "scripts/Audit.lean").read_text()
    route = re.findall(r'\("([\w:]+)", \x60\x60(RootedEdgeSupport\.[\w.]+)\)', audit)
    rows = ["manuscript\tmodule\tproof\tchallenge"]
    targets = json.loads((root / "scripts/targets.json").read_text())
    if len(targets) != len(route):
        raise SystemExit("Audit and target tables differ in length.")
    for (module, name, label, _), (key, proof) in zip(targets, route):
        if key != label or proof.split(".")[-1] != name:
            raise SystemExit(f"Unexpected audit entry {proof} for {label}.")
        rows.append("\t".join((source[label], "RootedEdgeSupport." + module,
                               proof, "RootedEdgeSupportChallenge." + name)))
    return "\n".join(rows) + "\n"


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    source = locations()
    statements = [
        {"lean": "RootedEdgeSupportChallenge." + name, "source": source[label],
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
        "classification": {"arxiv": ["q-bio.PE", "math.CO", "cs.DM"],
                           "msc2020": ["92D15", "05C60", "05C70"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": "Inferring Phylogenetic Networks with Maximum Pseudolikelihood under Incomplete Lineage Sorting",
             "authors": ["Claudia Solís-Lemus", "Cécile Ané"],
             "id": "doi:10.1371/journal.pgen.1005896", "type": "paper",
             "location": "Discussion on page 17 and reference 33",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "A Metric on the Space of Reduced Phylogenetic Networks",
             "authors": ["Luay Nakhleh"],
             "id": "doi:10.1109/TCBB.2009.2", "type": "paper",
             "location": "Definitions 5, 6 and 7, equation (1)",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Exploring spaces of semi-directed level-1 networks",
             "authors": ["Simone Linz", "Kristina Wicke"],
             "id": "doi:10.1007/s00285-023-02004-5", "type": "paper",
             "location": "Sections 2 and 3, Theorem 5.3",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Maximum Common Subelement Metrics and its Applications to Graphs",
             "authors": ["Lauro Lins", "Nivan Ferreira Jr.", "Claudio Silva", "Juliana Freire"],
             "id": "arXiv:1501.06774v1", "type": "paper",
             "location": "Theorem 1, equation (4)",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean, Mathlib, declaration and dependency audits, Comparator and exact graph comparisons."
        )}]},
        "status": {"question_status": "Claimed", "result_status": "Claimed",
                   "scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"]},
        "review": {"status": "AI reviewed and Lean verified", "notes": (
            "The library and Solution pass a declaration audit. Comparator checks Challenge "
            "against Solution with the Lean, nanoda and con-ron kernels. Tests compare exact "
            "distances against exhaustive internal-name assignments, reconstruct oriented graphs, "
            "check full-radius contexts, and exercise higher-level and parallel-edge support."
        )},
        "fidelity": {"divergences": (
            "Lean uses finite edge occurrences with taxon-fixed names. It proves the alignment "
            "metric, rooted response, forest orientation recovery, terminal subtree count, "
            "local context theorems and matching and support identities. The level-one CET "
            "specialization supplies connectivity, marker recovery and relocation to an abstract "
            "move graph. The interpretation of crown suppression, CET legality, incidence "
            "properties of a reduced tree of blobs and algorithmic cost are manuscript arguments."
        )},
        "alignment": {"namespace": "RootedEdgeSupportChallenge", "statements": statements},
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
