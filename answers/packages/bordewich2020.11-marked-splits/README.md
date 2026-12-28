# Marking invisible splits in four-tree hybridization

[Question bordewich2020.11](../../../questions/bordewich2020.11.json) · **Partial** · **AI reviewed and Lean verified** for the results in the [proof map](docs/FORMALIZATION.md)

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Verification](docs/VERIFICATION.md) · [Examples](checks/examples.json)

[Dagstuhl Seminar 19443, Section 5.1, item 9](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume09/issue10/19443/DagRep.9.10.134/DagRep.9.10.134.pdf#page=17) asks for a network of rank at most $k$ displaying four rooted binary trees in $c^k \operatorname{poly}(n)$ time. The unrestricted single-exponential bound remains open.

## When the search is single-exponential

In a compact display an invisible split is a fork of the network where none of the input trees branches. There are at most $k$ such splits. Adding one leaf per split makes every split visible at the same rank. A direct reconstruction can instead match two occurrences taking opposite outputs. This works even when some trees skip the split.

A search with a budget of $b\le k$ matches takes $2^{O(k)}b!\operatorname{poly}(n)$ time. Given an ancestry width limit $w$ on the selected pairs it can replace the factorial by $\max(1,w)^{2b}$. The width condition applies to each colour pair separately. On the reduced instances a sufficient set of matches can come from either of these sources.

* One match per invisible split recovers the compact witness up to renaming.
* A set of matches that protects one incoming pair at every conflict suffices for the rank bound. A conflict has two incoming arcs each used by two colours. One match may protect several conflicts along shared paths. A bipartite vertex cover gives a sufficient set of matches for a known witness.

Consequently $b=O(k/\log(k+2))$ or bounded $w$ gives the requested running time under the corresponding witness promise. Without restrictions, $b=k$ gives an exact factorial-time search in the parameter. Every successful branch outputs an ordinary binary network and its displaying images. Failure under a restricted budget or width excludes only the promised witnesses.

## Running a search

The [reference solver](algorithm/search.py) expects directed edge sets with one common plant and string names. In this example the four inputs have two distinct rooted triples.

~~~sh
PYTHONPATH=algorithm python3 -B - <<'PY'
from graphs import profile
from search import search
taxa = frozenset("abc")
def triple(x, y, z):
    return frozenset({("p", "r"), ("r", x), ("r", "f"), ("f", y), ("f", z)})
trees = tuple(triple(*t) for t in ("abc", "bac", "bac", "abc"))
network = search("p", taxa, trees, 1, matches=0, shortcut=False)
network.check("p", tuple(profile("p", t, taxa) for t in trees), 1)
print(network.rank)
PY
~~~

This prints `1`. Omit `matches` and `width` to use the unrestricted solver. For a proposed deletion forest the [forest search](algorithm/hulls.py) accepts the partition, rank budget and invisible-split budget, with an optional width limit. The [binary interface](algorithm/wire.py) reads and writes the delimited records described in the paper.

## Formal scope

Lean proves the marker, forest, rank, port reconstruction and finite order results. The paper proves the reduction, lifting, bipartite cover and end-to-end complexity bounds, including the single-tape statements. The [executable checks](checks/verify.py) replay examples and independently reconstruct switching clades from output words.

~~~sh
python3 -B checks/verify.py --check
python3 -B checks/sync_palomar.py --check
(
  cd lean
  lake build
  lake env lean -DwarningAsError=true scripts/Check.lean
  lake env lean -DwarningAsError=true scripts/Audit.lean
)
python3 -B checks/check_routes.py
~~~

[Lean project](lean/MarkedSplits.lean) · [Challenge](lean/palomar/MarkedSplits/Challenge.lean) · [Solution](lean/palomar/MarkedSplits/Solution.lean) · [Comparator](lean/palomar/MarkedSplits/comparator.json) · [Metadata](lean/palomar/MarkedSplits/formalization.yaml)

[Source archive](submission.zip) · [Archive digest](submission.sha256) · [Manifest](MANIFEST.sha256) · [License](LICENSE)
