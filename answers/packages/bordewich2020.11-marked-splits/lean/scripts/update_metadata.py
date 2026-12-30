#!/usr/bin/env python3
"""Write or check the proof alignment in Comparator order."""
from pathlib import Path
import argparse
import json

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/MarkedSplits"
out = palomar / "formalization.yaml"
title = "Marking invisible splits in four-tree hybridization"
scope = (
    "A compact display of rank r has at most r invisible splits. Markers make every "
    "split visible at the same rank. Local port matches can recover the witness "
    "or keep its rank bound by protecting paired arrivals. Finite matching families "
    "obey factorial and width bounds. The unrestricted four-tree EPT problem remains open."
)


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    statements = [
        {"lean": "MarkedSplits." + name, "source": source,
         "module": "MarkedSplits." + module, "status": "lean-verified"}
        for module, name, source in json.loads((root / "scripts/targets.json").read_text())
    ]
    if [entry["lean"] for entry in statements] != cfg["theorem_names"]:
        raise SystemExit("Comparator targets and source alignment differ.")
    return {
        "version": "v0.4",
        "project": {
            "name": title, "authors": ["Formal Phylogenetics research project"],
            "responsible_maintainers": ["The-Anh Vu-Le"],
            "license": "Apache-2.0", "description": scope,
        },
        "repository": {"role": "substantive-development"},
        "classification": {"arxiv": ["q-bio.PE", "math.CO", "cs.DS"],
                           "msc2020": ["05C05", "05C85", "92D15"]},
        "sources": [
            {"title": title, "authors": ["Formal Phylogenetics research project"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": "Algorithms and Complexity in Phylogenetics (Dagstuhl Seminar 19443)",
             "authors": ["Magnus Bordewich", "Britta Dorn", "Simone Linz", "Rolf Niedermeier"],
             "id": "doi:10.4230/DagRep.9.10.134", "type": "article",
             "location": "Section 5.1, item 9 on page 150",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Hybridization Number on Three Rooted Binary Trees is EPT",
             "authors": ["Leo van Iersel", "Steven Kelk", "Nela Lekić", "Chris Whidden", "Norbert Zeh"],
             "id": "doi:10.1137/15M1036579", "type": "article",
             "location": "Common chains in Section 2, Lemma 2, Figure 10",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "A quadratic kernel for computing the hybridization number of multiple trees",
             "authors": ["Leo van Iersel", "Simone Linz"],
             "id": "arxiv:1203.4067", "type": "article",
             "location": "Lemma 1 and the generator construction in Section 3",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean on coloured finite digraphs with planted trees, deletion forests, "
            "occurrences, port closure and order enumeration. A library and Solution "
            "audit checks axiom use and extracts manuscript dependencies."
        )}]},
        "status": {"question_status": "Partial", "result_status": "Partial",
                   "scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"],
                   "main_results": [
                       {"declaration": item["lean"], "file": item["module"].replace(".", "/") + ".lean",
                        "sorry_count": 0, "comparator_config": "palomar/MarkedSplits/comparator.json"}
                       for item in statements
                   ]},
        "review": {"status": "AI reviewed and Lean verified", "notes": (
            "Executable checks exercise marker insertion, forest restriction, "
            "anonymized reconstruction, shared components, width search, chain "
            "lifting and independent ordinary binary display validation."
        )},
        "fidelity": {"divergences": (
            "Lean proves the graph and finite counting results in the proof map. "
            "Ordinary network reduction and expansion, the vertex cover argument, "
            "the complete search algorithms and the single-tape time bounds are "
            "paper arguments. The Python implementation is independent of Lean."
        )},
        "alignment": {"namespace": "MarkedSplits", "statements": statements},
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
