# Source, theorem alignment and verification

Verification date: 1 December 2026 (America/Chicago).

## Literal question and status

The complete original Yule publication was inspected, especially equations (21)–(25), pp.50–51, and the final paragraph of Section III. Its comparison concerns the mean total species count: initially elevated percentage increases decline over successive time windows. It proposes extending the fresh-start mechanism beyond genera to families. Page 36 and Lambert's modern primary account confirm a clock per existing genus, independent of the number of species it contains. The extension retains this convention at every rank. A birth founds one taxon at its own rank and every subordinate rank, while existing taxa persist.

The arbitrary finite-rank all-time reinforcement and fixed-window comparison answer that theoretical extension under the same founding convention. Slower, equal and faster added rates have explicitly different asymptotic effects. Catalogue recommendation: **Claimed**, eligible for merge after integration review. This is an unpublished complete claim, not Literature/Solved. The stochastic construction and expectation bridge are justified in the manuscript but not formalized; Lean starts from the unchanged integrated mean drift. No sample-path ratio or extinction model is substituted.

## Statements and proof routes

All nineteen original theorem/lemma headers are preserved, including private helpers; no original target is weakened. Defs.lean, Challenge, Solution and the fourteen-target comparator config are byte-identical to the archived PR. Main.lean repairs the original implemented calculus proofs and completes its eleven missing obligations. No project axiom or library sorry remains.

| Manuscript claim | Formal result and route |
|---|---|
| Theorem 1: founder, drift and transform | initial, drift and transform; continuous primitives, exponential-order bounds, improper integration by parts and rank induction |
| Theorem 1: symmetry | perm_mean; commuting original extension operators, adjacent swaps and first-order integrating-factor uniqueness |
| Theorem 2: one clock, decline and reinforcement | one_clock, decline, reinforce and founder_rates; positive quotient derivative, monotone rate induction, derivative of window ratio, and founder derivatives |
| Theorem 3: all repeated-rate asymptotics | asymptotic; move a maximal clock last, use the transform for a strict maximum, integrate polynomial growth for a tie, then apply drift and scaled-curve window ratios |
| Theorem 4: identification | derivative_coefficients, finite_identification, rate_identifiability and labelled_rate; complete-homogeneous recurrence, inverse coefficient series, bounded-degree reciprocal polynomial and nonzero reciprocal roots |
| Theorem 5: evaluation | certified_error; all-order drift derivative bounds, Taylor Lagrange remainders, factorial-ratio estimates and the geometric majorant |

The manuscript was updated to the formal proof routes. The prior symmetry argument invoked general Laplace uniqueness; the formal proof instead commutes the extension operators, with no assumed uniqueness theorem. The prior asymptotic argument used a global partial-fraction representation; the formal proof constructs the same leading constant by strict/tied maximum induction. For complete-curve identification it uses the manuscript's explicit finite coefficient argument and unique derivatives on the nonnegative half-line, rather than reduced transform poles. For Taylor convergence it proves derivative bounds directly rather than relying on an exponential-polynomial representation. The quotient-positivity proof uses integration by parts to expose the same positive endpoint and nonnegative interior term as the manuscript's shifted-integral argument. All replacements preserve the original objects, hypotheses, constants and conclusions.

For a strict new maximum b, the leading coefficient is b times the preceding Laplace transform evaluated at b. For a tie of previous multiplicity k and coefficient C, the new coefficient is bC/k and the polynomial degree rises by one. These updates yield precisely the original lead definition, including all repeated rates. The primitive/polynomial limit follows from derivative-ratio bounds and the mean-value theorem, proved in the library. The logarithmic derivative follows from the original drift and the vanishing preceding/current mean ratio. Fixed-window limits follow from the scaled leading curve.

## Measured evidence

| Check | Result |
|---|---|
| Full pinned build | Passed; final batch 3723, fourteen targets |
| Lean and Mathlib | v4.37.0-rc1; revision 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 |
| Comparator | con-ron, NanoDa and default Lean kernel accepted all fourteen original targets |
| con-ron | 45,611 exported declarations accepted with --verified |
| Enforcing audit | 250 public/private declarations from Defs, Main and Solution using import all; Challenge excluded |
| Permitted axioms | propext, Classical.choice, Quot.sound only |
| Independent computation | 363 exact generator/coefficient/recovery checks, repeated/distinct high-precision formulas and finite-window comparisons |
| Example | Time 1, rates 1/4, 1/2, 1; enclosing rational bounds, approximate mean 4.379317473386632 |

The fourteen Challenge proof placeholders are intentional and isolated. The library and Solution have no sorry, admit, custom axiom, unsafe code or native_decide. Numerical Python is a separately checked implementation, not certified extraction. The manuscript's stochastic nonexplosion and process-to-mean construction, sample-path ratios and external empirical fitting are outside the formalization. No external registry submission or human specialist review is asserted.

## Literature, duplicates and next work

Primary sources inspected include the original pp.36 and 50–51; Lambert's account, especially the constant per-genus convention in Remark 3.3; Polito's generalized genus/species distribution models; and Chu–Adami's discrete Galton–Watson abundance model. These address different distribution or branching mechanisms. Bounded searches for higher-rank mean reinforcement, family founding and percentage growth located no direct published complete answer for this exact finite hierarchy. This is not a proof of novelty or priority. Existing neighboring Yule fit/catastrophe entries are separate whole questions; no duplicate whole contribution or separate catalogue ID for this advance was found.

The stochastic process-to-mean bridge and sample-path growth fluctuations are natural separate formalization work. They are not silently assumed as proved Lean results in this package.
