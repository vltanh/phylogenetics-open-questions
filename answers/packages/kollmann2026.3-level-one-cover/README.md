# A cut-arc characterization of finite orchard covering

[Catalogue question `kollmann2026.3`](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions/kollmann2026.3.json) asks which orchard networks have finite orchard covering number. The [paper](docs/paper.pdf) and [Lean development](lean/LevelOneCover/) give a characterization for finite simple rooted phylogenetic networks of arbitrary level, branching degree and reticulation indegree. A target is a tree displayed by an exact switching and restriction to any nonempty subset of the labels. Every pick must change the reference network. The target can ignore a pick.

Split at cut arcs leading to nonleaves, putting a leaf at each outgoing attachment. For each resulting piece and full switching, mark normalized rooted subgraphs by sets of active target labels. A trap contains an initial state, is closed under all available picks and avoids successful terminals. **Covering is finite precisely when every piece is trap-free.** The test uses the full switching hierarchy to update the labels. A smallest missed subtree can be lifted from one piece using a single descendant label per selected port. The exponential factor in recognition depends on the largest piece's arc count.

On binary level-one networks, covering is finite exactly when no shortcut has an alternative directed path with at least three interior vertices. Failure is witnessed by a displayed triple. In a binary network of higher level, all triples and full-label trees can have hits while exactly one quartet up to isomorphism fails. For a cover of size $c$ on $n$ labels, [align_cover](checks/general.py) constructs a cover of size at most $cn$ in which each target has a hit with the same survivor on both graphs. Such a cover needs at least $n$ rows because it must hit every singleton with a matching survivor. The value of the minimum finite cover is a separate problem.

* [Manuscript source](docs/paper.tex), [source review](SOURCE_AUDIT.md), [proof map](docs/FORMALIZATION.md) and [verification](VERIFICATION.md)
* [General decision and obstruction search](checks/general.py), [binary level-one recognition and construction](checks/level_one.py) and [reduction primitives](checks/network.py)
* [Challenge](lean/palomar/LevelOneCover/Challenge.lean), [Solution](lean/palomar/LevelOneCover/Solution.lean), [Comparator](lean/palomar/LevelOneCover/comparator.json) and [metadata](lean/palomar/LevelOneCover/formalization.yaml)
* [Standalone archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

## Examples

Run from the package directory with Python 3.10 or later. Vertex names are distinct strings and leaf names are their labels.

```sh
PYTHONPATH=checks python3 -B - <<'PY'
from general import finite_cover, first_trap, obstruction
from network import arcs

stack = arcs("r", {
    "r": ("p", "q"), "p": ("d", "h"), "q": ("s", "t"),
    "s": ("b", "u"), "u": ("a", "h"), "t": ("e", "k"),
    "h": ("k",), "k": ("c",),
})
assert not finite_cover(stack)
failure = first_trap(stack)
assert failure.verify()
assert obstruction(stack).leaves == {"a", "b", "c", "d"}

fan = arcs("r", {
    "r": ("d", "p", "h"), "p": ("a", "q"), "q": ("b", "u"),
    "u": ("e", "h"), "h": ("c",),
})
assert not finite_cover(fan)
assert finite_cover(fan, allow_root=True)
PY
```

`finite_cover` and `obstruction` in [general.py](checks/general.py) decompose the input. The former decides finiteness and the latter returns a smallest failed tree, or `None` when all tests pass. `first_trap` searches the supplied graph directly. For a full switching tree `tree`, `MaskSearch(net, tree, aligned=True).solve(mask)` returns a common-survivor row or `None`. The general routines default to excluding the root as the ordinary parent of a reticulated cherry. At a nonroot piece they always permit its local root. Binary inputs give identical answers under both conventions.

Bálint Kollmann, Yukihiro Murakami and Takatora Suzuki posed the question. Under The-Anh Vu-Le’s direction, OpenAI Codex contributed the mathematical derivation, manuscript, formal proofs and executable checks. The [source review](SOURCE_AUDIT.md) describes the graph infrastructure shared with related catalogue packages.

[Apache-2.0](LICENSE)
