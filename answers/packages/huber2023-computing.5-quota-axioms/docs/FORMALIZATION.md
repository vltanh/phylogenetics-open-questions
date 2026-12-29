# Lean proof map

The [statement table](theorem-map.tsv) gives a row for each Comparator target. The proof name is in the namespace `QuotaConsensus`. The matching theorem in both [Challenge](../lean/palomar/QuotaConsensus/Challenge.lean) and [Solution](../lean/palomar/QuotaConsensus/Solution.lean) is in `QuotaConsensusChallenge`. The [numbered references](paper_routes.tsv) record which results the proofs in the [paper](paper.tex) cite.

## Objects and quantifiers

* [Defs](../lean/QuotaConsensus/Defs.lean) defines `SP α` as a pair of finite subsets of the taxon type $\alpha$. Validity requires nonempty strict descendants and disjoint components. `Compatible` combines validity, the compulsory pairs, stem closure, the exclusive pair test and the forbidden triple test. The same module specifies rational support and the literal counterexample inputs.
* [Voting](../lean/QuotaConsensus/Voting.lean) gives a rule the whole input profile. Its axioms apply only on compatible ballots. `kind` is false for ordinary pairs and true for reticulate pairs. `Principles.neutral` compares any valid pairs of the same kind in any compatible profiles. `Represents` describes the result on that domain. The representation theorem quantifies over all rules before it introduces families.
* [Intersections](../lean/QuotaConsensus/Intersections.lean) distinguishes the coordinatewise intersection of profiles from `pool`, which acts on two positions of one profile. The pooling theorem assumes unanimity and invariance alone.
* [QuotaDefs](../lean/QuotaConsensus/QuotaDefs.lean) uses real weights. `DistinctTest` uses an injective profile on $\mathrm{Fin}\,3\oplus\iota$, where $\iota$ names the voters. Its equivalence to admissibility and the sufficiency theorem give compatibility on every finite taxon set. `DistinctUniversal` applies the test for all positive sizes. `RealUniversal` includes all normalized nonnegative weights. A selected pair has positive support, hence is valid.
* [CostDefs](../lean/QuotaConsensus/CostDefs.lean) distinguishes nonnegative prices for attaining the global minimum from strictly positive prices for describing every minimizer. `cheapest` allows either choice in a tie. The optimizer `choices` breaks ties by adding the stem.

## Proof locations

| Paper | Target | Library |
| --- | --- | --- |
| Theorem 1 | `representation` | [Coalition](../lean/QuotaConsensus/Coalition.lean) |
| Theorem 1 | `sufficient` | [Coalition](../lean/QuotaConsensus/Coalition.lean) |
| Theorem 1 | `necessary` | [Coalition](../lean/QuotaConsensus/Coalition.lean) |
| Theorem 1 | `unique_family` | [Coalition](../lean/QuotaConsensus/Coalition.lean) |
| Theorem 2 | `singleton_rule` | [Small](../lean/QuotaConsensus/Small.lean) |
| Theorem 2 | `pair_representation` | [Small](../lean/QuotaConsensus/Small.lean) |
| Theorem 3 | `stable_extension` | [Stability](../lean/QuotaConsensus/Stability.lean) |
| Lemma 4 | `anonymity_iff` | [Anonymous](../lean/QuotaConsensus/Anonymous.lean) |
| Lemma 4 | `responsiveness_iff` | [Anonymous](../lean/QuotaConsensus/Anonymous.lean) |
| Theorem 5 | `anonymous_bounds` | [Anonymous](../lean/QuotaConsensus/Anonymous.lean) |
| Theorem 6 | `threshold_characterization` | [Thresholds](../lean/QuotaConsensus/Thresholds.lean) |
| Theorem 7 | `majority_principles` | [Thresholds](../lean/QuotaConsensus/Thresholds.lean) |
| Theorem 7 | `majority_consensus` | [Thresholds](../lean/QuotaConsensus/Thresholds.lean) |
| Theorem 7 | `majority_greatest` | [Thresholds](../lean/QuotaConsensus/Thresholds.lean) |
| Theorem 8 | `veto_characterization` | [Veto](../lean/QuotaConsensus/Veto.lean) |
| Theorem 8 | `strict_characterization` | [Veto](../lean/QuotaConsensus/Veto.lean) |
| Theorem 9 | `pooling_characterization` | [Pooling](../lean/QuotaConsensus/Pooling.lean) |
| Lemma 10 | `distinct_test` | [Distinct](../lean/QuotaConsensus/Distinct.lean) |
| Theorem 11 | `fixed_size` | [Weights](../lean/QuotaConsensus/Weights.lean) |
| Theorem 12 | `weighted_admissible` | [Weights](../lean/QuotaConsensus/Weights.lean) |
| Theorem 12 | `exact_real_quotas` | [Weights](../lean/QuotaConsensus/Weights.lean) |
| Theorem 13 | `universal_iff` | [Sharp](../lean/QuotaConsensus/Sharp.lean) |
| Theorem 13 | `consensus_compatible` | [Core](../lean/QuotaConsensus/Core.lean) |
| Corollary 14 | `published_lemma_counterexample` | [Sharp](../lean/QuotaConsensus/Sharp.lean) |
| Corollary 14 | `distinctProfile_ok` | [Sharp](../lean/QuotaConsensus/Sharp.lean) |
| Corollary 14 | `distinctProfile_injective` | [Sharp](../lean/QuotaConsensus/Sharp.lean) |
| Corollary 14 | `quarters_ok` | [Sharp](../lean/QuotaConsensus/Sharp.lean) |
| Lemma 15 | `repair_domain` | [Coverage](../lean/QuotaConsensus/Coverage.lean) |
| Theorem 16 | `canonical_repairs` | [Repair](../lean/QuotaConsensus/Repair.lean) |
| Theorem 16 | `real_repairs` | [Coverage](../lean/QuotaConsensus/Coverage.lean) |
| Lemma 17 | `mixed_valid` | [Costs](../lean/QuotaConsensus/Costs.lean) |
| Lemma 17 | `mixed_cost` | [Costs](../lean/QuotaConsensus/Costs.lean) |
| Theorem 18 | `best_mixed` | [Costs](../lean/QuotaConsensus/Costs.lean) |
| Theorem 18 | `optimal_iff` | [Costs](../lean/QuotaConsensus/Costs.lean) |

## Proof dependencies

[Extend](../lean/QuotaConsensus/Extend.lean) proves that mapping a ballot by a taxon injection and adjoining the new root and singletons preserves compatibility. [Obstructions](../lean/QuotaConsensus/Obstructions.lean) realizes the pair, triple and stem conflicts on three taxa. These local ballots test arbitrary voter subsets in [Coalition](../lean/QuotaConsensus/Coalition.lean). [Distinct](../lean/QuotaConsensus/Distinct.lean) extends each ballot twice to tag it by voter identity, then pulls the local constraints back to the shared labels.

[Sharp](../lean/QuotaConsensus/Sharp.lean) derives the necessity of each rational bound from explicit four-taxon compatible ballots. [Core](../lean/QuotaConsensus/Core.lean) proves rational sufficiency by the common-support argument. [Weights](../lean/QuotaConsensus/Weights.lean) handles real support by proving admissibility and deriving necessity from integer thresholds. [Coverage](../lean/QuotaConsensus/Coverage.lean) places the selected system inside the compatible output at the default quotas. [Costs](../lean/QuotaConsensus/Costs.lean) compares an arbitrary competitor with the canonical edit decision having the same added stems.

The [scope report](REPORT.md) explains how the encoding theorem connects these results to networks. The [verification guide](VERIFICATION.md) covers the build, kernel checks and computational tests.
