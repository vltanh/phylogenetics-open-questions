# Metric rigidity and ambiguity of normalized quartet profiles

**Question:** `wqmc.3`, Avni–Cohen–Snir (2015), “Explore the properties of the weighted quartet fit measure wQfit.” This directory contributes precise positive-metric results; the broad catalogue question remains open.

For each induced quartet, write `I` for its internal length and `P` for the sum of its four pendant lengths. The weighting studied here is

\[
 w=\frac{2I}{P+2I}.
\]

The draft proves:

- Every positive **balanced six-leaf tree** is determined, up to one common positive scale, by its complete normalized quartet profile.
- Every positive **seven-leaf caterpillar** has the same property. Three actual leaf deletions give an exhaustive cover by rigid six-leaf restrictions, and the suppressed edges are recovered explicitly.
- Some positive **six-leaf caterpillars** are not determined even up to scale. The exact family
  `(1−25t,1−25t,12+15t,12+33t,1+29t,1+29t,1,1+2t,1+4t)`, for `−1/29<t<1/25`, has a constant fifteen-quartet profile. Distinct parameters are nonproportional and have weighted fit exactly one.
- Two stated local quartet observations uniquely recover an attachment to a fixed internal edge; a replacement path sum and one quartet recover an attachment to a pendant edge.

The score formula is verified against the primary TREE-QMC study implementation. That implementation uses empirical quartet weights. This draft explicitly supplies the metric weights above. **Their precise attribution to the original Avni full text remains unverified:** that full text and the author test archive could not be retrieved. The mathematical results are stated for the displayed normalization, and no source-identity assumption is hidden in a proof. See [SOURCES.md](SOURCES.md).

## Files

- [Draft manuscript](docs/paper.tex), and rendered [PDF](docs/paper.pdf).
- [Paper–Lean correspondence](docs/proof-map.md).
- [Lean main statements](lean/WeightedFit/Main.lean); supporting modules contain the same proofs as the manuscript.
- [Independent Palomar Challenge](lean/palomar/WeightedFit/Challenge.lean), [Solution](lean/palomar/WeightedFit/Solution.lean), [Comparator configuration](lean/palomar/WeightedFit/comparator.json), and [metadata](lean/formalization.yaml).
- [Exact rational graph checks](checks/verify.py) and [symbolic restriction checks](checks/verify_geometry.py).
- [Verification record](VERIFICATION.md) and [remaining research](RESEARCH.md).

## Verification status

The mathematical derivations and Lean source were reviewed by the research agent and a second agent. The independent exact checks pass. The proof library and Solution contain no `sorry`, `admit`, or custom axiom declarations; the Challenge has fifteen intentional theorem holes.

The pinned Lean build and local axiom audits passed for all fifteen formal targets. Comparator and NanoDa validation are pending. The pinned Lean/Mathlib versions and manifest follow `fischer2025-perfect.3-fixing-taxon-extremum`.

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
```

The manuscript contains complete finite-coordinate theorems. A proposed extension to all positive binary trees on at least seven leaves is recorded in `RESEARCH.md`, with the missing formal graph normalization and restriction/extension bridge identified. It is not a theorem of the submitted paper.
