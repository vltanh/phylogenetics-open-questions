# Joint inference of a rooted backbone and reticulation structure by triplet likelihood

[Question](../../../questions/dimple.3.json) · [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

A backbone constraint can be checked on a switching while searching over the entire rooted network. The candidate set need not display a tree chosen in advance. The objective is a product of model probabilities raised to observed rooted gene-triplet counts.

[General search](code/joint_network.py) enumerates rooted simple binary networks of prescribed rank. A recursion on current lineage positions computes finite-length triplet probabilities with independent inheritance. The switchings describe the feasible backbones. They do not couple parental choices of distinct lineages. The default branch length is one coalescent unit. The [comparison routine](code/unit_tail.py) orders rational polynomials in the common survival probability exactly.

Run from `code/` with a rational grid. Each inheritance value is considered in both orientations.

```python
from fractions import Fraction
from joint_network import joint_search

taxa = ("A", "B", "C")
counts = {taxa: {"A": 4, "B": 2, "C": 1}}
score, parents, switching, inheritance = joint_search(
    taxa, counts, rank=1, grid=[Fraction(1, 3)])
print(score.enclosure(18), parents, switching, inheritance)
```

The final vertices are the leaves in the order of `taxa`. Nonroot parent sets contain earlier vertices. The chosen parent at each reticulation gives a spanning tree, whose labelled part yields the backbone. Use `allowed` to filter candidates and `tail` for rational edge survival probabilities. The full graph search is intended for small instances.

[Gall search](code/joint_gall.py) uses a subset recurrence for an isolated simple gall. The function `continuous_solver` optimizes the smoothed saturated likelihood over both arm orders, the hybrid and the full inheritance interval. The function `candidate_solver` can optimize a finite-length upper bound on a grid.

[Lean](lean/JointGall.lean) · [Comparator](lean/palomar/JointGall/comparator.json) · [Source archive](palomar-source.zip) · [Checksum](palomar-source.sha256)
