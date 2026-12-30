"""Compare numbered TeX proof references to dependencies from the Lean audit."""
import json
from pathlib import Path
import re


def references(paper):
    pattern = (r"\\begin\{(theorem|lemma|corollary|proposition|example)\}.*?\\label\{([^}]+)\}.*?\\end\{\1\}"
               r"\s*\\begin\{proof\}(.*?)\\end\{proof\}")
    results = {}
    for _, label, body in re.findall(pattern, paper, re.S):
        assert label not in results, label
        results[label] = set(re.findall(r"\\ref\{([^}]+)\}", body))
    assert len(results) == len(re.findall(r"\\begin\{(?:theorem|lemma|corollary|proposition|example)\}", paper))
    return results


def main():
    root = Path(__file__).resolve().parents[1]
    paper = references((root / "docs/paper.tex").read_text())
    snapshot = (root / "docs/paper_routes.tsv").read_text()
    cited = {}
    for line in snapshot.splitlines():
        if line.startswith("#"):
            continue
        label, _, proved, *uses = line.split("\t")
        assert proved == "1" and label not in cited, label
        cited[label] = set(uses[0].split(",")) if uses else set()
    assert cited == paper and list(cited) == list(paper)
    proof_map = (root / "docs/FORMALIZATION.md").read_text()
    config = json.loads((root / "lean/palomar/WangNetworkSpine/comparator.json").read_text())
    routes = (root / "lean/.lake/route_deps.tsv").read_text()
    labels = {}
    deps = {}
    seen = set()
    for line in routes.splitlines():
        name, key, label, uses = line.split("\t")
        assert key == "WangNetworkSpineChallenge.Proof." + name and key not in labels, name
        seen.add("WangNetworkSpineChallenge." + name)
        assert label in paper and label in proof_map and f"`{name}`" in proof_map, name
        labels[key] = label
        deps[key] = uses.split(",") if uses else []
    assert seen == set(config["theorem_names"])
    assert list(labels.values()) == list(paper)
    derived = {label: set() for label in paper}
    for name, targets in deps.items():
        own = labels[name]
        derived[own].update(labels[t] for t in targets if labels[t] != own)
    for label in paper:
        assert derived[label] == paper[label], (label, derived[label], paper[label])
    print("Numbered proof references match the Lean dependencies.")


if __name__ == "__main__":
    main()
