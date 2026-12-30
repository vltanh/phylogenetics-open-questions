"""Compare the manuscript, target inventory and Lean proof dependencies."""

import json
from pathlib import Path
import re


def references(paper):
    env = r"(theorem|lemma|corollary|proposition)"
    pattern = (r"\\begin\{" + env + r"\}.*?\\label\{([^}]+)\}.*?\\end\{\1\}"
               r"\s*\\begin\{proof\}(.*?)\\end\{proof\}")
    results = {}
    for kind, label, body in re.findall(pattern, paper, re.S):
        assert label not in results, label
        results[label] = (kind, set(re.findall(r"\\ref\{([^}]+)\}", body)))
    assert len(results) == len(re.findall(r"\\begin\{" + env + r"\}", paper))
    return {label: (kind, refs & results.keys()) for label, (kind, refs) in results.items()}


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    root = Path(__file__).resolve().parents[1]
    docs = root / "docs"
    lean = root / "lean"
    paper = references((docs / "paper.tex").read_text())
    proof_map = (docs / "FORMALIZATION.md").read_text()
    claims = {}
    for line in (docs / "paper_routes.tsv").read_text().splitlines():
        if line.startswith("#"):
            continue
        label, env, proved, *used = line.split("\t")
        assert label not in claims and proved == "1"
        claims[label] = (env, set(used[0].split(",")) if used else set())
    assert paper == claims
    config = json.loads((lean / "palomar/WickedForests/comparator.json").read_text())
    selected = json.loads((lean / "scripts/targets.json").read_text())
    helpers = json.loads((lean / "scripts/routes.json").read_text())
    expected = []
    for module, name, label in selected:
        expected.append("WickedForests." + name)
        assert label in paper and label in proof_map and f"`{name}`" in proof_map, name
        source = (lean / "WickedForests" / (module + ".lean")).read_text()
        prefix = "" if module == "Finite" else "Proofs."
        local = name.split(".")[-1]
        assert re.search(r"^theorem " + re.escape(prefix + local) + r"\b", source, re.M), name
    assert expected == config["theorem_names"]
    labels = {"WickedForests." + name: label for _, name, label in selected}
    for _, name, label in selected:
        parts = name.split(".")
        internal = ".".join(["WickedForests", *parts[:-1], "Proofs", parts[-1]])
        labels[internal] = label
    labels.update({"WickedForests." + name: label for name, label in helpers})
    assert set(labels.values()) == paper.keys()
    routes = (lean / ".lake/route_deps.tsv").read_text()
    derived = {label: set() for label in paper}
    seen = set()
    for line in routes.splitlines():
        source, name, label, uses = line.split("\t")
        assert source == label == labels[name] and name not in seen
        seen.add(name)
        for target in filter(None, uses.split(",")):
            if labels[target] != label:
                derived[label].add(labels[target])
    assert seen == labels.keys()
    prose = set()
    for line in (docs / "route_scope.tsv").read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        label, edge, reason = line.split("\t")
        assert reason and label in paper and edge.startswith("-") and edge[1:] in paper
        prose.add((label, edge[1:]))
    observed = set()
    for label, (_, cited) in paper.items():
        assert derived[label] <= cited, (label, derived[label], cited)
        observed.update((label, edge) for edge in cited - derived[label])
    assert observed == prose, (observed - prose, prose - observed)
    print("Manuscript references and Lean dependencies match the stated proof scope.")


if __name__ == "__main__":
    main()
