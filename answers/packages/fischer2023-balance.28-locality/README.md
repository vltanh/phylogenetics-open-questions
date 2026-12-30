# Locality of Colless-like tree balance indices

**Claimed.** Fischer et al. list locality of the Colless-like indices as open on page 173 of their [2023 survey](https://doi.org/10.1007/978-3-031-39800-1_16). Mir, Rotger and Rosselló introduced the family and gave a criterion for [soundness](https://doi.org/10.1371/journal.pone.0203401).

For any permitted set of internal outdegrees and any faithful, permutation-invariant dissimilarity, the index is local exactly when the ratios `f(d)/(d−1)` agree on the permitted degrees. A single scan tests the criterion. If two ratios differ, the algorithm returns a pair of equal-leaf trees witnessing failure. When two different degrees are allowed, every local index assigns zero to some tree that is not fully symmetric.

[Paper (PDF)](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Lean proofs](lean/CollessLocal/Results.lean) · [Palomar metadata](lean/palomar/CollessLocal/formalization.yaml)

Run `python3 checks/locality.py '{"2":1,"3":3}'` to construct a witness, or `python3 checks/verify.py` to reproduce the exact finite checks. The paper also gives sharp first-witness bounds and quantifies how the effect of a single substitution grows along an ancestor path.

The Lean library proves all 17 targets, including the locality classification, soundness results, first-witness bounds, exact path defects, and uniform upper bounds. The manuscript derives the sharp growth rates from the path formulas and the number of leaves added per level.

From `lean/`, run `lake build`, `lake env lean scripts/Audit.lean`, and `lake env lake comparator --config=palomar/CollessLocal/comparator.json`.
