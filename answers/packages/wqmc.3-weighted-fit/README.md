# Metric rigidity and ambiguity of normalized quartet profiles

**Question:** `wqmc.3`, Avni–Cohen–Snir (2015), “Explore the properties of the weighted quartet fit measure wQfit.” This directory contributes precise positive-metric results; the broad catalogue question remains open.

For each induced quartet, write `I` for its internal length and `P` for the sum of its four pendant lengths. The weighting studied here is

\[
 w=\frac{2I}{P+2I}.
\]

The complete positive metric profiles give the following results.

- Every positive **balanced six-leaf tree** is determined, up to one common positive scale, by its complete normalized quartet profile.
- Every positive **seven-leaf caterpillar** has the same property. Three actual leaf deletions give an exhaustive cover by rigid six-leaf restrictions, and the suppressed edges are recovered explicitly.
- Some positive **six-leaf caterpillars** are not determined even up to scale. The exact family
  `(1−25t,1−25t,12+15t,12+33t,1+29t,1+29t,1,1+2t,1+4t)`, for `−1/29<t<1/25`, has a constant profile. Distinct parameters are nonproportional and have weighted fit exactly one.
- Two stated local quartet observations uniquely recover an attachment to a fixed internal edge; a replacement path sum and one quartet recover an attachment to a pendant edge.

Equation (1) of Avni, Cohen and Snir gives this weighting on additive quartets because the two largest four-point sums are equal. The score uses the product of the two quartet weights, as in the formula below their Eq. (4) and the TREE-QMC implementation. The printed Eq. (2) repeats one factor. See [the source discussion](SOURCES.md).

## Files

- [Draft manuscript](docs/paper.tex), and rendered [PDF](docs/paper.pdf).
- [Paper and Lean correspondence](docs/proof-map.md).
- [Lean main statements](lean/WeightedFit/Main.lean); supporting modules contain the same proofs as the manuscript.
- [Independent Palomar Challenge](lean/palomar/WeightedFit/Challenge.lean), [Solution](lean/palomar/WeightedFit/Solution.lean), [Comparator configuration](lean/palomar/WeightedFit/comparator.json), and [metadata](lean/formalization.yaml).
- [Exact rational graph checks](checks/verify.py) and [symbolic restriction checks](checks/verify_geometry.py).
- [Verification record](VERIFICATION.md) and [remaining research](RESEARCH.md).

## Verification

The pinned Lean library and Solution build and pass the axiom audit. Comparator matches the Challenge and verifies the Solution with Lean, NanoDa and verified Con-Ron. Exact graph and rational checks verify the quartet tables, affine profile, and restriction identities.

From this directory:

```sh
python checks/verify.py
python checks/verify_geometry.py
python lean/scripts/sync_challenge_defs.py --check
python checks/source_audit.py
```

The first and third commands require only Python's standard library; the geometry check requires SymPy. The Python audit checks source alignment. Run the pinned Lean build and target axiom audit separately.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/WeightedFit/comparator.json
```

The manuscript contains complete finite-coordinate theorems. A proposed extension to all positive binary trees on at least seven leaves is recorded in `RESEARCH.md`, with the missing formal graph normalization and restriction/extension bridge identified. It is not a theorem of the submitted paper.
