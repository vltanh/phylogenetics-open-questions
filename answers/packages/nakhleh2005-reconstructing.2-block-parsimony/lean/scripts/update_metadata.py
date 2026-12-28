#!/usr/bin/env python3
"""Write or check the proof alignment in Comparator order."""
from pathlib import Path
import argparse
import json

import yaml


root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/BlockParsimony"
out = palomar / "formalization.yaml"
title = "An approximation scheme for block parsimony on phylogenetic networks"
scope = (
    "A shared display for a gap-free alignment on a binary network of fixed "
    "level admits an efficient polynomial-time approximation scheme. Exact word "
    "elimination, a factor k+1 bound and conflict certificates for shared "
    "blocks also apply with masks. The formal statements use a partition into "
    "single-entry parts and give the size bound and ratio on normalized inputs. "
    "For a fixed species tree the heuristic achieves one third of the best savings "
    "from a matching of candidate transfers using at most one transfer per block."
)


def metadata():
    cfg = json.loads((palomar / "comparator.json").read_text())
    statements = [
        {"lean": "BlockParsimonyChallenge." + name, "source": source,
         "module": cfg["solution_module"], "status": "lean-verified"}
        for _, name, source in json.loads((root / "scripts/targets.json").read_text())
    ]
    if [entry["lean"] for entry in statements] != cfg["theorem_names"]:
        raise SystemExit("Comparator targets and source alignment differ.")
    return {
        "version": "v0.4",
        "project": {
            "name": title, "authors": ["The-Anh Vu-Le"],
            "responsible_maintainers": ["The-Anh Vu-Le"],
            "license": "Apache-2.0", "description": scope,
        },
        "repository": {"role": "substantive-development"},
        "classification": {"arxiv": ["q-bio.PE", "math.CO", "cs.DS"],
                           "msc2020": ["05C85", "68W25", "92D15"]},
        "sources": [
            {"title": title, "authors": ["The-Anh Vu-Le"],
             "type": "original-proof", "location": "../../../docs/paper.pdf",
             "relationship": "other", "note": scope},
            {"title": "Reconstructing Phylogenetic Networks Using Maximum Parsimony",
             "authors": ["Luay Nakhleh", "Guohua Jin", "Fengmei Zhao", "John Mellor-Crummey"],
             "id": "doi:10.1109/CSB.2005.47", "type": "article",
             "location": "Definitions 1, 4 and 6, Theorem 1 and Section 5",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "On computing the maximum parsimony score of a phylogenetic network",
             "authors": ["Mareike Fischer", "Leo van Iersel", "Steven Kelk", "Celine Scornavacca"],
             "id": "doi:10.1137/140959948", "type": "article",
             "location": "Lemmas 5.3 to 5.5 and Theorem 5.7",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Finding a most parsimonious or likely tree in a network with respect to an alignment",
             "authors": ["Steven Kelk", "Fabio Pardi", "Celine Scornavacca", "Leo van Iersel"],
             "id": "doi:10.1007/s00285-018-1282-2", "type": "article",
             "location": "Theorem 1, Corollary 2 and Section 5, p. 542",
             "relationship": "background", "author_endorsement": "not-contacted"},
            {"title": "Bounding the Softwired Parsimony Score of a Phylogenetic Network",
             "authors": ["Janosch Döcker", "Simone Linz", "Kristina Wicke"],
             "id": "doi:10.1007/s11538-024-01350-9", "type": "article",
             "location": "Theorem 4 and Section 9",
             "relationship": "background", "author_endorsement": "not-contacted"},
        ],
        "automation": {"methods": [{"method": "agent", "tool_setup": (
            "Lean proofs on ordered parent maps, min-sum elimination, incidence "
            "counts and finite local search. The local audit inspects all library "
            "and Solution declarations and compares proof dependencies with the paper."
        )}]},
        "status": {"question_status": "Claimed", "result_status": "Claimed",
                   "scope": scope, "sorry_count": 0, "sorry_in_definitions": 0,
                   "axioms": cfg["permitted_axioms"],
                   "main_results": [
                       {"declaration": name, "file": "palomar/BlockParsimony/Solution.lean",
                        "sorry_count": 0, "comparator_config": "palomar/BlockParsimony/comparator.json"}
                       for name in cfg["theorem_names"]
                   ]},
        "review": {"status": "AI reviewed and Lean verified", "notes": (
            "Primary sources distinguish private site trees from shared block trees "
            "and fixed symbols from wildcards. Executable checks compare raw switching "
            "and state enumeration with exact scores, certificates, strip repairs and transfer menus."
        )},
        "fidelity": {"divergences": (
            "Lean proves the finite recurrences and ratio, including one-exit "
            "suppression, bounded zones and a geometric stopping rule for best shifts. "
            "The matching bound uses finite gain tables and the greedy choice inequalities. "
            "Verifying the hypotheses for conventional graph inputs, calendar construction, running times "
            "and executable implementations are outside Lean."
        )},
        "alignment": {"namespace": "BlockParsimonyChallenge", "statements": statements},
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
