# Lean scope

The definitions use real-valued integrals for a chart with posterior density, symmetric reflected proposal and a measure-preserving involution, together with a finite uniform redraw of its physical-tree representation. They encode the exact probability of a shared rejection and the correction to holding mass. The example uses the transition probabilities of uniform-frequency HKY85 with transition multiplier 2, and rate 1 for each transversion. The three leaf columns and compact time prior are explicit.

| Manuscript | Lean declarations |
| --- | --- |
| Theorem 1, standard Metropolis and shared rejection | `original_reversible`, `added_mass_bounds`, `swap_flux_symmetric` |
| Theorem 1, balance and dominance | `chart_reversible_and_dominant`, `projected_reversible_and_dominant` |
| Proposition 2, homogeneous HKY example | `symmetric_triplet_weight`, `triplet_switch_bound`, `triplet_strict_positive_mass` |

All eight proof bodies are unfinished Lean drafts. The tree-coordinate eligibility and uniform orientation measure properties enter as hypotheses in the general Lean statement. The manuscript verifies them by the cophenetic encoding. Tierney's asymptotic variance theorem is cited in the manuscript. Lean compilation, the Palomar comparator and the axiom audit are deferred. Challenge and Solution share the same signatures, with Solution referring to the draft proof module. The toolchain and Mathlib revisions are pinned.
