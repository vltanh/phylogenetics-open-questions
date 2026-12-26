# Selection and prior-work record

## Selected question

`yang2014-quartetbased.3`, Yang et al. (2014), *Quartet-based methods to reconstruct phylogenetic networks*, doi:10.1186/1752-0509-8-21. The source asks for a theoretical relation between the filter percentage, mutation rate and branch length (p.10). Its exact rule on p.9 uses a percentage of the **mean trivial full-split weight**, with equality retained.

Repository screening found no prior directory or PR body for this question. The coordinating agent checked 213 PRs and 62 root research ledgers. Public literature searches on 29 November 2026 for QuartetSuite/QuartetA/QuartetS threshold analysis did not locate a prior proof of the stated sharp rate-uniform classification. Search-result collisions with a different orthology method also called QuartetS were excluded. This is a bounded search, not an exhaustive priority certification.

## Earlier candidate parked

`yang2014-quartetbased.2` asks for ancestral sequence reconstruction by resolving reticulate blocks into underlying trees. A generic block dynamic program would overlap established network parsimony algorithms, including *Maximum Parsimony on Phylogenetic Networks* (2012) and *Treewidth-based algorithms for the small parsimony problem on networks* (2022; https://pmc.ncbi.nlm.nih.gov/articles/PMC9392953/). The source also concerns implicit split networks, whose drawing vertices do not automatically have invariant ancestral meanings. No new result for .2 is claimed or packaged.

## Established

1. Exact literal JC quartet and actual trivial full-split formulas.
2. Complete pointwise successful-percentage interval.
3. Sharp all-rate iff: `c=100/3` and `s≥t/3` for equal pendants.
4. Finite mixture preservation, including the common minimizing trivial-weight candidate.
5. Deterministic summary perturbation bound.
6. Rational unequal-pendant obstruction, despite satisfying the mean-pendant length condition.

The proof of the false-weight inequality uses both endpoints in the affine internal-fidelity coordinate. A monotonicity shortcut is invalid because the derivative changes sign at pendant fidelity 1/2.

## Open

- Complete all-rate characterization with arbitrary unequal pendant lengths beyond equal pairs within the true cherries.
- A single global rule for larger trees/networks, whose trivial weights and reconstructed internal splits need not have these formulas.
- Other substitution models, reticulate mixtures on different topologies, and unrestricted rate-law inference.
- Statistical confidence calibration without an externally justified population margin.

The broad source question remains partial. No modifications to shared catalogue rows are made by this single-directory PR.

## Primary source

https://link.springer.com/article/10.1186/1752-0509-8-21

The source was read directly, including its PDF Algorithm QuartetA on p.9. Mathematical formulas are independently derived here; no figure or long passage was copied.

## Extension round: 29 November 2026 — overall Partial

The follow-up closes the full paired-cherry family `(a,a,b,b)`: the exact all-rate criterion is `c=100/3` and `s≥(a+b)/6`. No ratio restriction on `a/b` is imposed. The original broad question remains **Partial**.

The literal site-law calculation revealed that the average of cross-pair trivial candidates is not always the source normalizer. One cherry's candidate can switch. Ignoring that minimum would prove the wrong model. The true-split comparison improves relative to the equal-pendant law at fixed geometric-mean fidelity. The cross-candidate false comparison improves too; the switched candidate needs an additional inequality.

For the latter, the exact polynomial after sixth-root substitution has degree 26. Homogenizing in `v`, `u−v`, `1−u` yields 299 positive coefficients; the term `48v^25(1−u)` supplies strictness. The integer generator and Lean polynomial identity record the complete certificate. This turns the exploratory conjecture into a complete algebraic proof for the family. Necessity follows from saturation and a common right-slope lemma for the minimum of candidates.

The mixture extension uses actual post-mixture minima. Its lower bound is the sum of component minima; its upper bound is the sum of cross-candidate means. Exact tests include mixtures for which the actual normalizer is strictly larger than the sum of component normalizers, so no common-minimizer assumption is hidden.

The discovery stopped at this closed family theorem. Arbitrary pendant classification, larger networks, non-JC models, and general reticulate topology mixtures remain open. No claim that the broad source question is solved is made.
