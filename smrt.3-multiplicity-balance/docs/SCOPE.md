# Formal scope and source review

## Status: Claimed

The package now provides the requested multiple-individual SMRT-ML
extension in the original theoretical clock-CFN model. The earlier
closest-pair-only gap is closed by a global composite likelihood fit,
strict KL/ML arguments, and an explicit species-triple error bound.
Classical compatible-triple assembly completes the consistency proof;
specialized conflict handling was optional in the original wording.

Review date: 29 November 2026. Lean compilation is intentionally unrun.

## Exact correspondence

The proof library uses actual finite normalized nonnegative profiles,
positive count masses, the exponential MSC pair-mismatch function, literal
individual-triple sums, and probability measures. It contains no custom
axioms or source-level proof admissions. `sync_targets.py --check` checks
the independent definitions, target headers and variable contexts against
the proof library; it does not elaborate Lean.

| Manuscript result | Proof source |
|---|---|
| Positive-part TV is half the L1 distance | `Weights.twice_imbalance` |
| Exact lower bound and an attained worst-case profile | `Weights.pooled_margin_bound`, `sharp_margin`, `strict_robustness_iff` |
| Actual Exp(1) mismatch integral | `Integration.msc_pair_integral` |
| Physical terminal and cross formulas | `MSC.base_physical`, `cross_physical` |
| Every imbalance reverses at `f = δ/3`, margin at least `δ/24` | `MSC.chosen_reversal_bound`, `constructive_reversal` |
| Universal two-rate preservation iff weights agree | `MSC.universal_preservation_iff` |
| Common weights preserve all positive clock-CFN rates | `MSC.common_weight_repair` |
| Positive rank one, balance and separability equivalence | `Multiplicity.rank_one_iff_separable`, `balance_characterization` |
| Full universal count-design characterization | `Multiplicity.universal_count_characterization` |
| Literal all-individual score equals histogram contraction | `Pooling.all_individual_score_contraction`, `weighted_locus_contraction` |
| Exact tensor normalization and two products per entry | `Pooling.tensor_count_total`, `tensor_multiplication_count` |
| Pointwise clock-CFN likelihood contrast and ordering | `Pooling.cfn_likelihood_contrast`, `cfn_likelihood_dominance` |
| Independent-locus tail and finite union | `Concentration.repaired_triple_error_bound`, `simultaneous_repaired_error_bound` |
| Literal rooted CFN pruning and strict-model realization | `Likelihood.clock_pattern_orbits`, `clock_cfn_realization` |
| Physical correlations, orbit recovery and finite mixture closure | `Likelihood.coalescent_correlation_domain`, `orbit_recovery_from_correlations`, `correlation_orbit_mixture`, `mixture_is_strict_clock` |
| Complete ordered closed-model coordinates | `Likelihood.ordered_orbit_coordinates` |
| Population KL inequality and equality criterion | `Likelihood.finite_gibbs`, `finite_gibbs_equality` |
| Actual global positive-data ML fit | `Likelihood.clock_fit_feasible`, `clock_fit_optimal` and its four pooling certificates |
| Exact maximal-orbit global ML selection | `Likelihood.maximal_orbit_is_global_ml` |
| Strict exclusion of every wrong-topology parameter | `Likelihood.wrong_topology_strictly_worse`, `positive_ml_neighborhood` |
| Five-test probability bridge over all triples | `Likelihood.orbit_tests_positive_iff`, `orbit_test_weighted_sum`, `simultaneous_ml_error_bound` |
| Equal-locus sample rate | `Likelihood.equal_locus_squared_weights`, `equal_locus_exponent` |

The arbitrary-rate equivalence in the manuscript combines the two-rate
necessity target with `common_weight_repair`. The common profile formula
under separable counts follows by substitution in the same definitions.
Finite-alphabet score contraction applies to log likelihood by choosing
the score function. No unproved equality is assumed to identify the
literal sum with its contracted representation.

## Hypotheses that must remain visible

- Positive sample counts at every locus, at least three species, and at
  least one locus for the full count characterization.
- Complete aligned sites within each locus. Counts, lengths and weights
  are fixed independently of the observed characters.
- Pair-coalescence rate one in all ancestral populations for the physical
  interpretation. CFN is a clock within each locus; its positive rate may
  vary between loci.
- Whole-locus independence for the probability bound; arbitrary dependence
  among sites and individuals within each locus.
- Fixed deterministic weights in that bound. Conditional application with
  data-derived weights would need additional justification.

The algebraic robustness targets admit real `γ ≤ D`; the manuscript uses
the biological specialization `0 ≤ γ ≤ D`. The physical mismatch formula
is defined for all real times, while biological tree ages are nonnegative
and the counterexample uses strictly positive ages. The concentration
target accepts arbitrary real deterministic weights; the method uses
normalized nonnegative weights. These are stronger formal domains, not
weaker formal substitutes for the manuscript statements.

## Background and implementation boundaries

The integration target performs the actual exponential integral. The
standard biological identification of the pair waiting time as Exp(1),
MSC sampling consistency under additional individuals, and the conditional
CFN emission formula are cited model semantics. The package does not
formalize the complete random genealogy or aligned-sequence construction.

The cost target counts the two scalar multiplications for each supplied-
histogram tensor entry. The manuscript's full-loop arithmetic work follows
from reading input histograms and traversing species triples; rational bit
complexity, Python execution semantics and BUILD correctness are not Lean
targets. The Python implementation is checked against independent literal
enumeration, and BUILD is explicitly credited as prior work.

Pointwise likelihood dominance is now combined with actual global fitting
and strict finite Gibbs inequality. A maximal mixed-orbit count selects a
global profile-ML topology using exact rational comparisons; PAV supplies
fitted branch probabilities. Exact powered likelihoods are an optional
audit, not the normal topology selector. Closest-pair output is only an
additional diagnostic. The four positive-data PAV certificates
and global optimizer are proved in source. Formal score comparisons assume
strictly positive candidate probabilities. Real.log at zero is never used
to encode a positive observation's likelihood.

The implementation also supports zero empirical orbit counts through the
closed model. The paper supplies the ordinary zero-pseudocount limit,
including the `t log t` boundary term. That limiting argument is not a Lean
optimization target; the actual consistency proof only uses the explicitly
formalized positive empirical neighborhood. Independent exact tests include
all zero-count boundary patterns at the chosen finite denominator.

The completed consistency theorem uses a common fixed positive CFN rate,
or a fixed finite iid distribution of positive rates. This finite mixture
matches the formal `Weights` construction. The whole-locus histogram laws
may differ as sample counts vary, but their three-lineage expectations
are common and they are independent across loci. Arbitrarily varying
positive rate laws are covered only under the stated nonvanishing weighted
mean margin condition; no unconditional uniform-signal claim is made.

The final species-tree implication uses the classical fact that all true
rooted triples identify the binary tree and the stipulated compatible-input
behavior of BUILD. That established combinatorial theorem is external;
the new 5-tests union bound is an actual probability-measure statement.

## Verification status

The pinned Mathlib API and binder use were independently reviewed by the
coordinating agent. The deterministic source synchronizer verifies 42
targets. Independent exact and numerical checks run successfully. No Lean
compiler, kernel check, runtime axiom printout, Comparator or NanoDa was
run. Standard permitted axioms are configured as `propext`, `Quot.sound`,
and `Classical.choice`; a transitive runtime dependency audit is pending.
No human specialist or original-author endorsement is claimed.
