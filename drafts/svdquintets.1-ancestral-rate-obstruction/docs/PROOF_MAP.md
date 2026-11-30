# Paper and Lean alignment

## Status

The Lean development is a source-reviewed **uncompiled draft**. Its library and independent Solution contain complete proof bodies and no custom axioms or admissions. The Challenge deliberately replaces theorem bodies with placeholders. Source synchronization and exact numerical validation do not imply successful elaboration, kernel checking or Comparator execution.

## What the model actually calculates

`Defs.lean` starts from the evaluated charged-lineage first-event equations, rather than a matrix assumed to be an MSC distribution.

| Definition | Mathematical meaning |
| --- | --- |
| `Charge` | Four JC Fourier characters, represented by `Fin 4` with XOR |
| `Counts` | Numbers of lineages carrying each of the three nonzero charges |
| `moves` | All six Kingman charge-pair merger types and their actual multiplicities; zero-rate moves removed |
| `exitRate` | `choose(k,2) + r*k`, combining coalescence and Fourier decay |
| `rootMoment` | The infinite-root first-event recurrence, ending at empty-charge factor 1 |
| `convolve` | Exact contribution of each exponential term through the first-event integral |
| `edgePoly` | The full finite-population exponential-polynomial recursion |
| `atLogTwo` | Evaluation using `exp(−j log 2) = 2⁻ʲ` |
| `reducedMoment` | Three actual ancestral populations at rates 1, 1 and 2, with each new taxon's charge inserted at its node |
| `reducedFlatQ` | Rational Fourier flattening obtained from that recurrence |
| `actualFourier` | Restores all five positive-rate pendant attenuations |
| `siteFlattening` | Literal inverse-Walsh site-pattern flattening, with normalization `4⁻⁵` |

The largest initial state has five charged lineages. Every positive merger reduces the number by one or two, so recursion depth five is sufficient. Exit rates strictly decrease along every such transition. Thus the convolution denominator is nonzero; there is no discretization of the continuous coalescent waiting time.

The standard JC Fourier and MSC first-event interpretations are external mathematical background. The paper derives the displayed recurrences directly. The formal proof starts from their exact closed evaluation and verifies every matrix entry used in the rank witness. It does not postulate a low-rank or full-rank matrix as a model axiom.

## Numbered results and exact scope

| Paper result | Lean declarations | Alignment and boundary |
| --- | --- | --- |
| Theorem 1: the population-model minor | `model_minor_eq_certificate` | The complete selected `16 × 16` model minor equals the four displayed blocks. A finite rational `decide` proof checks the recursive definitions; no `native_decide` or external numeric oracle is used. |
| Theorem 1: determinant certificate | `certificate_zero_det`, `certificate_one_det`, `certificate_blocks_det_ne_zero`, `model_minor_det_ne_zero`, `real_model_minor_det_ne_zero` | The same exact fractions as the paper, transported from rational to real matrices. |
| Theorem 1: full rank | `reduced_flat_rank_sixteen`, `actual_fourier_rank_sixteen`, `site_flattening_rank_sixteen` | Rank is proved for the actual positive-pendant Fourier flattening and the literal site-pattern flattening. |
| Theorem 1: rank-ten obstruction | `reduced_flat_not_rank_ten`, `site_flattening_not_rank_ten` | Explicit negation of rank at most ten. |
| Corollary 2: an open parameter region | `nonzero_minor_near`, `full_rank_near` | A continuous matrix family through the computed witness has full rank on a neighborhood. Parameter continuity follows from the finite exponential formulas described in the paper. |
| Corollary 2: generic density transfer | `analytic_nonzero_dense`, `analytic_full_rank_dense` | Mathlib's analytic identity principle proves density from one nonzero witness on an open connected domain. The actual parameterized minor's analyticity is an explicit input, derived for the MSC formulas in the paper; the measure-zero refinement uses the separately cited standard theorem. |
| Lemma 3: rooted-cherry upper bound | `representative_cases`, `symmetric_pair_rank_le_ten`, `cherry_with_leaf_channels_rank_le_ten`, `invertible_leaf_transport` | Ten actual unordered state-pair types, explicit row factorization and arbitrary leaf channels. MSC exchangeability identifies the symmetric ancestor tensor. |
| Lemma 3: marginalization | `marginal_as_product`, `marginal_rank_le` | Summing out columns is multiplication by an explicit summation matrix; rank cannot increase. |
| Theorem 4: larger-tree implication | `full_rank_lifts_from_marginal` and the computed full-rank witness | The matrix implication is formalized. The tree restriction/extension, MSC sampling consistency, existing quartet ranks and genericity arguments are the stated external background. |

The manuscript's tree-level classification is a corollary, with the combinatorial and analytic argument supplied in the manuscript. The Lean file is not represented as a construction of all labeled species trees or a formalization of the entire MSC probability space.

## Rank transport

The two-leaf Fourier matrix has 16 rows and 64 columns. Rows and selected columns are grouped by total group charge. Every off-diagonal charge block vanishes by the uniform ancestral distribution. The selected diagonal blocks are `B₀,B₁,B₁,B₁`, with all 16 selected rows distinct and all 16 selected columns distinct.

The rational determinant calculation first proves the model's minor is nonzero. `Rat.cast_det` then supplies the real minor statement. `Matrix.rank_submatrix_le` and the 16-row upper bound prove full rank.

Positive pendant factors form nonsingular diagonal matrices. The Walsh matrix has determinant 16, and its Kronecker powers are nonsingular. Existing Mathlib determinant and rank lemmas therefore transport full rank to the literal site-pattern flattening. No numerical singular-value threshold enters the proof.

## Larger trees and genericity

Three mathematically distinct cases are used in the paper.

1. A rooted cherry has rank at most ten by symmetry. An ordinary quartet marginal supplies the known generic lower bound ten.
2. A pair that is not an unrooted cherry is separated by some quartet. The known incorrect-quartet rank-sixteen result supplies a full-rank marginal.
3. An unrooted cherry that is not rooted has topology `(a,(b,R))`. For at least five leaves, a triple in `R` produces the present five-taxon witness. Positive path subdivisions and unchanged rates preserve its marginal; the formal marginalization lemma lifts rank sixteen.

The actual population formulas are analytic on the positive parameter domain because they are finite combinations of exponentials, sums, products and quotients with nonzero denominators. A nonzero analytic minor has a measure-zero zero set. The zero-set theorem is cited separately. Finite union over pairs gives simultaneous generic classification.

## Independent checks

The exact verifier does more than reproduce the displayed determinant. A forward individual-charge process and a backward count-state recursion agree on all 1,024 Fourier entries. Inverse Walsh transformation gives 1,024 strictly positive site probabilities totaling one. Exact rational elimination verifies all ten literal and Fourier ranks and the five quartet marginals.

The coordinating agent separately implemented a full labeled-partition CTMC with zero-charge lineages retained, using SciPy matrix exponentials. Its 512 comparisons against the witness and clock control agree to roundoff. This independently checks the model reduction used by the exact certificate. It is a numerical audit, not a replacement for the rational proof.

## Source-access boundary

The 2022 SVDquintets abstract and official metadata were retrieved, but the full paper could not be fetched. Richards' 2021 thesis, Chapter 3, was read directly and explicitly includes internal-population rate parameters. The draft proves a self-contained obstruction for that population-specific relaxed-clock model. It makes no claim about uninspected implementation details or SVD-score ordering.

## Submission-source synchronization

The script `lean/scripts/sync.py` copies all definitions and declaration headers into two independent modules, preserving namespaces and section assumptions. Solution retains all proof bodies; Challenge replaces only theorem bodies with deliberate holes. Both import only Mathlib. The generated target list, Comparator configuration and axiom-audit script name the exact statements to be checked later.

The supplied proof scripts are complete drafts, but no Lean build, axiom inventory, Comparator or NanoDa execution has occurred.
