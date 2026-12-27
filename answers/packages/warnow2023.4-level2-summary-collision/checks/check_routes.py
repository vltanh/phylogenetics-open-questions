"""Check numbered proof references against the dependencies exported by Lean."""

from pathlib import Path
import re


root = Path(__file__).resolve().parents[1]
lean = root / "lean" if (root / "lean").is_dir() else root
text = (root / "docs/paper.tex").read_text()
env = "(theorem|lemma|corollary|proposition)"
label = r"\\label\{([^}]+)\}"
proof = (r"\\begin\{" + env + r"\}.*?" + label +
         r".*?\\end\{\1\}\s*\\begin\{proof\}(.*?)\\end\{proof\}")
paper = {}
for kind, key, body in re.findall(proof, text, flags=re.S):
    assert key not in paper
    paper[key] = kind, set(re.findall(r"\\ref\{([^}]+)\}", body))
assert len(paper) == len(re.findall(r"\\begin\{" + env + r"\}", text))
expected = {}
for line in (root / "docs/paper_routes.tsv").read_text().splitlines():
    if line.startswith("#"):
        continue
    name, kind, proved, *edges = line.split("\t")
    assert proved == "1" and name not in expected
    expected[name] = kind, set(edges[0].split(",") if edges else [])
tables = {key for key in re.findall(label, text) if key.startswith("tab:")}
for _, citations in paper.values():
    citations.difference_update(tables)
assert expected == paper
rows = [s.split("\t") for s in (lean / ".lake/route_deps.tsv").read_text().splitlines()]
owner = {name: key for key, name, _, _ in rows}
assert set(owner.values()) == set(paper) and len(owner) == len(rows)
actual = {key: set() for key in paper}
for key, name, result, uses in rows:
    assert key == result
    for other in filter(None, uses.split(",")):
        if owner[other] != key:
            actual[key].add(owner[other])
for key, (_, cited) in paper.items():
    assert actual[key] == cited, (key, actual[key], cited)
print("Numbered proof references match Lean dependencies.")
