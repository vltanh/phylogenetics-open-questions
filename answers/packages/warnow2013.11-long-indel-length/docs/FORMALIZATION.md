# Proof correspondence

The [manuscript](paper.pdf) and [proof references](paper_routes.tsv) use the labels of the [TeX source](paper.tex). The analysis treats pairwise state frequencies under a fixed indel history. The [definitions](../lean/LongIndelLength/Defs.lean) describe probability tables, distances, tolerances, tails and length bounds. The [word model](../lean/LongIndelLength/Model.lean) describes increasing matchings, conditional label laws and search risk.

## Theorem 1. Supplied homology and calibration

[Determinant](../lean/LongIndelLength/Determinant.lean) factors the true joint determinant, bounds its perturbation by row replacement and takes logarithms using a positive determinant floor. The scalar quartet comparison assumes the tree supplies a gap of at least twice the internal edge lower bound. [Matching](../lean/LongIndelLength/Matching.lean) bounds the change in any empirical frequency by the overlap discrepancy for nonempty matchings, unions per-pair errors and proves the root requirement in equation (7).

[Words](../lean/LongIndelLength/Words.lean) derives the supplied-alignment bound from a true increasing submatching and a deterministic comparison of estimated and true empirical entries on the tolerance event. A full true matching is a special case. For each entry the conditional indicators are independent. [Concentration](../lean/LongIndelLength/Concentration.lean) proves the Hoeffding bound and its counterpart for alternating dependent classes using Mathlib's sub-Gaussian moment estimates.

## Theorem 2. Coverage

[Tail](../lean/LongIndelLength/Tail.lean) proves the jump inequalities and tail bounds, with the integrated exponential moments or the drift and compensated second moment as hypotheses. [Coverage](../lean/LongIndelLength/Coverage.lean) bounds the squared rate at a fixed attempted length using the start count, truncates each possible loss by the root length and proves normalized convergence for any summable first hazard. The manuscript constructs the path filtration, counts starts, derives the compensators and evaluates the mixed-geometric rate sums. Lean does not construct the continuous-time process.

## Theorem 3. Estimated alignments

A candidate in `WordMatch N M T` consists of subsets of cardinality $T$ from the two words, enumerated in order. The relation `orderedTruth` preserves and reflects strict order on matched pairs. In `wordLaw` a true match has the given joint law, a false match has the product of its marginals, and matches with disjoint label sets have independent indicators. State-independent histories with independent label substitutions give these properties as explained in the manuscript.

[Words](../lean/LongIndelLength/Words.lean) proves a coloring of candidate conflicts, derives the empirical table's mean and instantiates the search bound for a data-dependent maximizing matching. The hypothesis that a fully true candidate exists is equivalent to coverage of at least $T$. [Determinant](../lean/LongIndelLength/Determinant.lean) proves the exact attenuation identity in equation (9) and the deterministic maximum comparison. [Search](../lean/LongIndelLength/Search.lean) gives the union bound for a finite candidate family and bounds its size for increasing matchings. The prefix recurrence and its complexity analysis are manuscript arguments.

## Theorem 4. Search and length bounds

[Budget](../lean/LongIndelLength/Budget.lean) gives the rounding bound using observed lengths, integrates a conditional risk bound over histories, and proves the sufficient length in equation (12). The insertion tail lemma in [Tail](../lean/LongIndelLength/Tail.lean) uses the stopped insertion moment at slack $\kappa/4$. For the finite first-moment variant, `insertion_second_bound` uses an upper bound on the compensator and a second-moment estimate on its martingale. `insertion_first_moment` proves the denominator margin in equation (13) is eventually positive and the resulting error tends to zero when $(1+\sigma)b_{1,a}<\sigma$. The process derivation, the path interpretation of the quartet margin, the assembly of the tree and asymptotic consequences of the exponential budgets are manuscript arguments.

## Verification

The [Solution](../lean/palomar/LongIndelLength/Solution.lean) imports the proof library. The [Challenge](../lean/palomar/LongIndelLength/Challenge.lean) imports the definitions and word model. [The declaration audit](../lean/scripts/Audit.lean) runs `collectAxioms` on all declarations of the proof library and Solution. It admits only `propext`, `Classical.choice` and `Quot.sound`. The [Comparator configuration](../lean/palomar/LongIndelLength/comparator.json) passed local replay with Lean, NanoDa and verified Con-Ron.

The [finite checks](../checks/verify.py) enumerate start overlaps including clipped ends, approximate a finite continuous-time example by uniformization, verify empirical perturbations, compare the prefix search to exhaustive enumeration, test the coloring, and integrate a finite label law exactly. The budget checks include a first-hazard profile with divergent second moment and a feasible positive-exponent example.
