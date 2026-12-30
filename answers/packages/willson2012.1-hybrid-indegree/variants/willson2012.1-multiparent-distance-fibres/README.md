# Sampling and exact distance fibres for reticulations with arbitrarily many parents

[Manuscript](docs/paper.pdf) · [Source](docs/paper.tex) · [Lean statements](lean/palomar/MultiParent/Challenge.lean) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

For a single hybrid with an observed root and a private anchor at each parent, linear constraints on the inheritance probabilities and a rational inverse describe every pseudometric attachment with the given average distances. When the true arm bases lie on a rooted tree and the arms, private pendants and hybrid pendant are positive, the law, parent distances and terminal lengths are identifiable exactly when at most one parent lacks a second sampled tip. The criterion allows arbitrary pseudometric competitors. In a star, a separate sharp criterion covers zero lengths.

## Reconstruction

For parent $i$, let $R_i$ and $R_y$ be the observed distances from the root to its private anchor and to the hybrid tip, respectively. Write $D_{ij}$ for anchor distances and $Y_i$ for the distance between the hybrid tip and anchor $i$. For proposed positive probabilities $q$ of sum one, the recovered private pendant $b_i$ and hybrid pendant $c$ satisfy

$$
2q_i b_i = Y_i - \sum_j q_j D_{ij} - R_y + \sum_j q_j R_j,
\qquad
c=R_y-\sum_i q_i R_i+\sum_i q_i b_i.
$$

Subtract the private pendants from the corresponding root and off-diagonal anchor distances to recover the upstream scaffold. Each additional tip at a parent fixes the corresponding private pendant by a root triangle. The paper gives linear inequalities for pseudometric feasibility and a uniqueness test using only the linear equations in the positive model on a fixed core.

## Sampling with zero lengths

For a star the distances identify each arm plus its private pendant, and each arm multiplied by its probability. A parent's probability is free when the second sampled tip is missing or the arm has zero length. A free probability can decrease when its arm vanishes or its private pendant is positive. There is ambiguity exactly when such a decrease can be transferred to a different free coordinate.

## Exact computation

```sh
python3 -B infer_attachment.py checks/example.json
```

The [example](checks/example.json) uses a branching tree above the terminal arms. Its recovered law is $(1/2,1/3,1/6)$. The [solver](infer_attachment.py) expects a square distance matrix in the order root, hybrid tip, private anchors and additional tips. The field `parents` gives the number of anchors. The array `witnesses` lists the zero-based parent indices of the additional tips in matrix order. Entries may be integers, decimals or rational strings. Optional `probabilities` specify a candidate law to test.

The output reports feasibility and uniqueness in the pseudometric model. If the data admit multiple solutions, it provides distinct examples. With `probabilities` the first solution uses the supplied law and uniqueness still refers to the full fibre. Inconsistent input syntax, witness observations or a rejected candidate give an error. Elimination with strict inequalities is intended for small exact inputs and can grow rapidly.

## Relation to Willson’s question

[Willson (2012)](https://doi.org/10.1186/1748-7188-7-13) asks whether identifiability extends to larger hybrid indegrees. A second tip at a parent and a sampled relative at a higher fork have distinct roles. This result concerns local attachment distances with positive inheritance and labelled parents. It contributes a sampling theorem for one hybrid. The general question about Willson’s single-side hypothesis is addressed separately in the catalogue. An upstream distance matrix need not determine a network topology.

The formalization proves the known-law inverse, unknown-law image and fibre, convexity, recovery on forked cores, the tree sampling criterion and the star criteria for strictly positive and nonnegative lengths.

See [credits](docs/CREDITS.md) for authorship and sources.
