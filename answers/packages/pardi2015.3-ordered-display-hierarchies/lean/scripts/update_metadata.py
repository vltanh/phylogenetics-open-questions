"""Render or check the statement map and scope in Comparator order."""

import argparse
import json
from pathlib import Path
import re

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/OrderedDisplays"
out = palomar / "formalization.yaml"
map_path = root.parent / "docs/theorem-map.tsv"
title = "Recovering reticulation order from weighted displays and ordered sites"
scope = (
    "Independent stationary binary Markov switches with nonzero eigenvalues of absolute value "
    "below one choose incoming attachments on a rooted weighted branching skeleton. Distinct "
    "routes to the same taxon must have distinct lengths. The display marginal and lags 3 and 6 "
    "identify the skeleton, total attachment lengths, decision hierarchies and switch laws up to "
    "child and state swaps. A finite word bound applies to binary symmetric site data with a root "
    "reference taxon. Figure S10 has a sharp three-site bound without a reference for all positive lengths. "
    "With tied route lengths distinct triangles can have identical ordered laws."
)


def locations():
    paper = (root.parent / "docs/paper.tex").read_text()
    labels = re.findall(r"\\begin\{(theorem|lemma|proposition|corollary)\}(?:\[.*?\])?\\label\{([^}]+)\}", paper)
    return {label: f"{kind.capitalize()} {i} ({label})"
            for i, (kind, label) in enumerate(labels, 1)}


def declaration_map():
    source = locations()
    audit = (root / "scripts/Audit.lean").read_text()
    route = re.findall(r'\("([\w:]+)", \x60\x60(OrderedDisplays\.[\w.]+)\)', audit)
    rows = ["manuscript\tmodule\tproof\tchallenge"]
    targets = json.loads((root / "scripts/targets.json").read_text())
    if len(targets) != len(route):
        raise SystemExit("Audit and target tables differ in length.")
    for (module, name, label, _), (key, proof) in zip(targets, route):
        if key != label or proof.split(".")[-1] != name:
            raise SystemExit(f"Unexpected audit entry {proof} for {label}.")
        rows.append("\t".join((source[label], "OrderedDisplays." + module,
                               proof, "OrderedDisplaysChallenge." + name)))
    return "\n".join(rows) + "\n"


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    source = locations()
    statements = [
        {"lean": "OrderedDisplaysChallenge." + name, "source": source[label],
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
                           "msc2020": ["92D15", "60J10", "05C05"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": "Reconstructible Phylogenetic Networks: Do Not Distinguish the Indistinguishable",
             "authors": ["Fabio Pardi", "Céline Scornavacca"],
             "id": "doi:10.1371/journal.pcbi.1004135", "type": "paper",
             "location": "Figure 3 and Discussion on page 16",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "S1 Text to Reconstructible Phylogenetic Networks",
             "authors": ["Fabio Pardi", "Céline Scornavacca"],
             "id": "doi:10.1371/journal.pcbi.1004135.s001", "type": "supplement",
             "location": "Pages 20 to 21, Figure S10",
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
            "against Solution with the Lean, nanoda and con-ron kernels. Rational enumeration "
            "exercises the lag identities, finite emission argument, graph recovery, reference "
            "calibration, Figure S10 separation and tied-path ambiguity."
        )},
        "fidelity": {"divergences": (
            "Lean represents a display by root distances and common-depth thresholds. "
            "The intrinsic skeleton theorem compares graphs under the occurrence and height naming "
            "rule. Network theorems use this registration, a decreasing natural level, "
            "at least two distinct children at each nonroot internal vertex, and positive "
            "arc lengths. Site theorems with a reference take selected routes to all taxa. "
            "The reference attenuation is shared or recovered when both roots branch. "
            "The passage from the published drawing to weighted tripods is by inspection. "
            "The results concern population laws and total attachment lengths. The deterministic error estimate is formal. The sampling argument applies the finite-chain variance bound and Chebyshev in the manuscript."
        )},
        "alignment": {"namespace": "OrderedDisplaysChallenge", "statements": statements},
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
