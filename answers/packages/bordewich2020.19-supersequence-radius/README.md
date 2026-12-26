# Supersequences, centers and medians at bounded edit distance

The [Dagstuhl working group](https://doi.org/10.4230/DagRep.9.10.134) asks about the maximum number of edits to any input. See the [catalogue question](../../../questions/bordewich2020.19.json), [paper](docs/paper.pdf), [TeX](docs/paper.tex) and [proof guide](docs/REPORT.md).

* **Shortest Common Supersequence.** For input lengths from m to M and a target cap L at least M, the [search](checks/solver.py) branches at most L − m + 1 ways to depth L − M. The first insertion needed by a violated input suffices.
* **Center String.** For unit-cost edits the [algorithm](checks/center.py) groups strings by local edit data relative to an anchor. A bounded sample preserves all radius-r centers. The remaining search interleaves alignments to a common word. The bound is fixed-parameter in r and can be large in practice.
* **Median String.** A [reduction](checks/median.py) from Clique gives W[1]-hardness for the maximum distance of an optimum to an input. Every optimum in the construction has radius k + 1. Private filler letters make the inputs distinct. This uses a growing alphabet.

## Checks

Run from the package directory with Python 3 and the pinned Lean toolchain.

```sh
python3 -B checks/verify.py
python3 -B checks/full_edits.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

Lean proves the insertion search, the representative lemma, local cut calculations, alignment transport from cut certificates, bounded center search and the clique reduction including the exact optimum radius. The center sampling theorem assumes the availability of the cut certificates. Section 3 derives them and bounds the profile data on paper. The time bounds and the parameterized hardness of Clique are external to Lean.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness. The [comparison configuration](lean/palomar/InsertionRadius/comparator.json) and [statement map](lean/palomar/InsertionRadius/formalization.yaml) specify the targets.
