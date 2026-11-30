# Exact mathematical and formal scope

**Source-reviewed, uncompiled.** No elaboration or kernel success is claimed.

## Objects and interpretation

`Weight α` is a Euclidean vector indexed by all subsets of the finite non-anchor taxa `α`. The additional anchor taxon is retained. A split is its side away from that anchor. `IsTree` requires nonnegative weights, zero weight on the empty split, and a laminar nonzero support. Full-set clades encode the anchor's pendant edge; singleton clades encode other pendant edges. Nonbinary trees are included by allowing arbitrary laminar supports and zero lengths.

`Chain` literally stores a finite sequence of Euclidean segments whose endpoint supports have laminar union. `bhv` is the infimum of their lengths. Nonempty cone paths and lower Euclidean bounds are proved, as is equality with Euclidean distance inside an orthant. No pre-existing BHV metric or pruning theorem is taken as an assumption.

The standard split-orthant representation of unrooted graph trees is credited background. The code does not construct graph trees and prove Buneman's representation theorem; its object of study is the same split-defined orthant complex used in the mathematical manuscript.

`retainedBhv` separately restricts all path vertices to clades contained in `L`. `retained_isometry` proves it equals the ambient distance at supported endpoints by erasing coordinates. This resolves the possibility that ambient paths could reactivate missing taxa and create a shortcut. `retained_pruning_lipschitz` uses the intrinsic retained distance explicitly.

`prune` **sums** concatenating edges. It is not the modified `L²` merging map of Towering space.

## Main claims and targets

| Paper | Independent Challenge / Solution target | Scope |
| --- | --- | --- |
| Theorem 1 | `chain_pruned_length_le` | All finite polygonal orthant paths, arbitrary topology changes |
| Theorem 1 | `global_pruning_lipschitz`, `retained_pruning_lipschitz` | Ambient and intrinsic target path infima |
| Theorem 1 sharpness | `sharp_family`, `sharp_factor` | Equality examples for every number of missing taxa; optimal universal factor |
| Lemma 2 | `fiber_comparable`, `fiber_card_le` | Literal laminar split fibers; no assumed multiplicity bound |
| Lemma 3 | `retained_isometry` | Explicit coordinate erasure and confined-path infima |
| Lemma 4 | `prune_norm_le`, `prune_segment_le` | Signed coordinate differences and all common-orthant segments |
| Proposition 5 | `relaxed_zero_iff`, `relaxed_monotone`, `relaxed_target_stability` | Exact global split-coordinate definition |
| Proposition 5 | `neighborhood_in_relaxation`, `residual_certificate`, `fiber_distance_certificate` | All radii and every extension candidate; necessary bounds only |
| Proposition 6 | `relaxed_iff_finite_lp`, `simultaneous_relaxation_iff_lp` | Finite support enumeration and explicit linear row constraints; shared anchor in simultaneous statement |
| Section 5 | `sixty_four_taxon_witness` | Explicit exact logarithmic-factor obstruction |
| Proposition 7 | `local_distance`, `local_residual_formula`, `local_projected_residual`, `local_target_formula`, `local_neighborhood_obstruction` | Positive binary four-taxon witness, target lengths 2,1,1, small-radius inequality |

All 24 independent statement headers match the library declarations, with only wrapper theorem names changed where a library declaration lives inside `Chain`.

## Deliberate limits

- Sharpness is universal as a function of the number `m` of deleted taxa; the code gives equality examples on `m+3` taxa for every `m`. It does not claim a separate uniqueness classification of all equality cases.
- The finite LP description is exact. Its number of orthants is not bounded polynomially, and no implementation of a full global optimizer is claimed.
- The simultaneous-profile theorem uses a common retained anchor. The single-projection result can choose any retained taxon as anchor.
- No inverse path-lifting theorem, converse residual-distance estimate, statistical significance test, or general extension-space mean theorem is asserted.
- Source-correction claims are limited to the retrieved 2018 arXiv v1. Final publisher text was not obtained.

## Checking procedure

`sync_challenge_defs.py --check` requires byte-identical copied definitions, normalized-identical library/Challenge/Solution headers, an exact Comparator target list, and no proof admissions. It does not parse or type-check Lean.

The prospective enforcing `Audit.lean` examines library declarations and all Solution targets, rejecting axioms outside the standard whitelist. It has not been executed. Compilation and Comparator/NanoDa are still required before calling the formalization kernel-verified.
