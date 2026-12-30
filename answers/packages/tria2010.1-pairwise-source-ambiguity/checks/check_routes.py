"""Compare numbered TeX proof references to dependencies from the Lean audit."""
import json
from pathlib import Path
import re

if not __debug__:
    raise SystemExit("Run with Python assertions enabled")


def references(paper):
    pattern = (r"\\begin\{(theorem|lemma|corollary|proposition|example)\}.*?\\label\{([^}]+)\}.*?\\end\{\1\}"
               r"\s*\\begin\{proof\}(.*?)\\end\{proof\}")
    results = {}
    for _, label, body in re.findall(pattern, paper, re.S):
        assert label not in results, label
        results[label] = set(re.findall(r"\\ref\{([^}]+)\}", body))
    assert len(results) == len(re.findall(r"\\begin\{(?:theorem|lemma|corollary|proposition|example)\}", paper))
    labels = set(re.findall(r"\\label\{([^}]+)\}", paper))
    for uses in results.values():
        assert uses <= labels, uses - labels
        uses.intersection_update(results)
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
        assert len(uses) <= 1
        cited[label] = set(uses[0].split(",")) if uses and uses[0] else set()
    assert cited == paper and list(cited) == list(paper)
    proof_map = (root / "docs/FORMALIZATION.md").read_text()
    config = json.loads((root / "lean/palomar/PairwiseAmbiguity/comparator.json").read_text())
    routes = (root / "lean/.lake/route_deps.tsv").read_text()
    labels = {}
    deps = {}
    seen = []
    rows = ["label\tLean declaration\tComparator target\tstatus"]
    for line in routes.splitlines():
        name, key, label, uses = line.split("\t")
        assert key.startswith("PairwiseAmbiguity.") and key not in labels, name
        target = "PairwiseAmbiguityChallenge." + name
        rows.append("\t".join((label, key, target, "Lean verified")))
        seen.append(target)
        row, = [s for s in proof_map.splitlines() if s.startswith(f"| `{label}` | `{name}` |")]
        assert label in paper and f"| `{name}` |" in row, name
        module = re.search(r"\(\.\./lean/PairwiseAmbiguity/(\w+)\.lean\)", row)[1]
        source = (root / "lean" / "PairwiseAmbiguity" / (module + ".lean")).read_text()
        assert re.search(r"^/-- `" + re.escape(label) + r"` [\s\S]*? -/\ntheorem " +
                         re.escape(key.rsplit(".", 1)[1]) + r"\b", source, re.M), name
        labels[key] = label
        deps[key] = uses.split(",") if uses else []
    assert seen == config["theorem_names"]
    assert rows == (root / "docs/theorem-map.tsv").read_text().splitlines()
    assert list(dict.fromkeys(labels.values())) == list(paper)
    derived = {label: set() for label in paper}
    for name, targets in deps.items():
        own = labels[name]
        derived[own].update(labels[t] for t in targets if labels[t] != own)
    for label in paper:
        assert derived[label] == paper[label], (label, derived[label], paper[label])
    print("Numbered proof references match the Lean dependencies.")


if __name__ == "__main__":
    main()
