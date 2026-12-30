# Mathematical and source review

## Status

The draft has complete Lean source proofs, an independent root-agent mathematical/source review, exact finite checks and deterministic Challenge/Solution synchronization. **No Lean process was invoked.** Elaboration, kernel acceptance, transitive axiom dependencies, Comparator and Nanoda remain unchecked.

The review distinguished a mathematical proof from a plausible Lean source script. The source audit proves only exact synchronization, matching target signatures, absence of solution proof holes/custom axioms, and the declared import boundary. It does not certify Lean acceptance.

## Model and quantifiers

- `Topology := Fin 3` is the three unrooted quartet resolutions.
- `mscProb` is the standard MSC quartet law in signal `u=1-exp(-d)`; its continuous-time derivation is cited background. `positive_branch_realization` shows every `0<u<1` corresponds to a finite positive branch.
- `errorProb` is a stated symmetric, known channel, with correct-call probability `(1+2r)/3`. It does not infer `r` from bootstrap values or gene length.
- `observedProb` sums over the actual latent gene resolution. `observed_formula` proves the composition; no conclusion is embedded in an assumption.
- `likelihood` is a product of these observed probabilities, justified by independent loci. `normalizer` represents the factor of three per locus; `log_likelihood` includes that factor explicitly.
- `Panel ι := ι → Fin 3 → Nat` permits every finite multiplicity array. Necessity does not concern a single fixed class-count vector. A two-locus fixed-panel exception is both explained and checked.
- `Winner` preserves the complete maximizing set, including ties. Fixed weights are nonnegative in the characterization.
- `expectedScore` is the finite sum of one-locus probability-weighted indicators. Its gap identity uses linearity; the formal statement does not assert asymptotic consistency.

## Paper-to-proof map

| Paper | Lean declaration(s) | Substance |
|---|---|---|
| Lemma 1 | `observed_formula`, `log_likelihood`, `likelihood_order` | Actual latent MSC/error composition and exact log-likelihood weighting |
| Theorem 2 | `portability_interval_iff`, `portability_iff` | Necessary and sufficient portability class, including empty/uninformative cases |
| Lemma 3 | `ratios_from_integer_panels` | Natural-count comparisons determine a positive ratio by rational density |
| Lemma 4 | `proportional_rigidity_on` | Derivative identity and three equally spaced interior points force equal fidelities |
| Corollary 5 | `interval_decision_change` | Midpoint weights and the iff force an actual maximizing-set change in every interval |
| Theorem 6 | `three_gene_reversal`, `witness_no_common_weights`, `witness_difference` | Exact rational likelihood reversal and crossing polynomial |
| Theorem 7 | `returning_winner`, `returning_difference` | Same three observed calls have unique winners 0,1,0 at increasing signals |
| Theorem 8 | `witness_low_posterior`, `witness_high_posterior`, `witness_posterior_bounds`, `arbitrarily_decisive` | Exact replication posteriors, finite bounds and arbitrary confidence |
| Theorem 9 | `population_score_gap`, `population_score_gap_pos` | Fixed positive weights can retain the correct population preference |

The paper baseline `B` equals Lean's `baseline - Real.log normalizer`. Definitions are shared verbatim between modular and independent files. The Solution concatenates source modules into isolated sections of `GeneWeightsChallenge`; it imports only Mathlib and does not import the Challenge.

## Independent review coverage

The root research agent checked the observation marginalization, rational ratio argument, zero patterns, derivative rigidity, unrestricted panel necessity, constructive sufficiency, exact reversal and posterior bounds. The interval extension was separately checked: clearing derivative denominators yields a quadratic; second and first finite differences at three interior points force its coefficients to vanish. The midpoint contradiction then proves the local decision-change corollary.

The root reviewer requested explicit fidelity/correct-call distinction, the fixed-panel quantifier guard, the literal log-likelihood bridge, the finite population-score identity, and the returning-winner witness. These were incorporated. The paper states that decisive repeated profiles may be rare and that portability failure is compatible with the correct population preference.

Pinned Mathlib source signatures were inspected for log/product identities, positive log order, derivative congruence under eventual equality, rational density and casts, finite sums, power order and geometric-power convergence. The source was reviewed against Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. No compiler output or axiom dependency set is represented as observed evidence.

## Independent checks

`checks/verify.py` enumerates full latent-gene profiles and full observed profiles for small panels, independently from the factorized formulas. It checks the proposed portability class, explicitly protects the fixed-panel exception, verifies both crossing polynomials and all displayed rational likelihoods, checks replication bounds, and certifies six within-interval reversals with exact rational powers. `checks/verification.json` records counts and exact witnesses.

The source audit and metadata validation are in `checks/source-audit.json` and `checks/metadata-validation.json`. PDF and archive reports are included separately. These checks are meaningful finite corroboration, not proofs of universal statements or substitutes for kernel checking.
