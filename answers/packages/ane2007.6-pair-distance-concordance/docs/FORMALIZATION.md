# Lean statement scope

- `replacement_identity` relates the without-replacement histogram of one finite occupancy vector to the iid histogram of its relative frequencies. The correction puts real mass `1 / g` at distance zero.
- `nearest_common_core` proves that three pairwise adjacent split sets in an abstract fixed-rank compatible family share the common core of the first two sets.
- `regular_triad_calibration` gives the uniform topology marginal and the iid distance probabilities for a regular family of triads under the stated size, distance and incidence hypotheses.
- `component_evidence` factors a sum of cohort likelihoods into weighted products of single-locus sums.

The manuscript gives the finite and infinite convex-hull characterizations, the graph extremal argument, the binary-tree realization of the regular triads, the balanced fixed-cohort construction, and the sparse posterior algorithm. The split-family and triad results take their structural assumptions as inputs.

Build with `lake build` from `lean/` and inspect the solution dependencies with `lake env lean scripts/Audit.lean`. The exercise interface and proofs live in `palomar/PairDistanceConcordance/Challenge.lean` and `palomar/PairDistanceConcordance/Solution.lean`. The Comparator configuration is `palomar/PairDistanceConcordance/comparator.json`.
