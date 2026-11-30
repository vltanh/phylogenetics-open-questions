# Formal scope and source review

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

Pointwise likelihood dominance is exactly a log-likelihood contrast at
corresponding clock parameters. It is not a unique-optimizer theorem or a
general substitution-model ML consistency theorem. The reference decoder
is the binary closest-pair rule; the finite-alphabet tensors may be reused
by other score functions.

## Verification status

The pinned Mathlib API and binder use were independently reviewed by the
coordinating agent. The deterministic source synchronizer verifies 22
targets. Independent exact and numerical checks run successfully. No Lean
compiler, kernel check, runtime axiom printout, Comparator or NanoDa was
run. Standard permitted axioms are configured as `propext`, `Quot.sound`,
and `Classical.choice`; a transitive runtime dependency audit is pending.
No human specialist or original-author endorsement is claimed.
