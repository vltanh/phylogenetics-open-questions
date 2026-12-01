# Coordinating review

Review updated: 1 December 2026. **Status: Claimed**, subject to the precise
model and verification boundaries in the paper and submission metadata.

## Mathematical review

The count generator records the three nontrivial Klein-group charges. Its
six merger types account for every pair of nonzero charges; equal charges
cancel, while unequal charges combine into the third charge. Every nonzero
transition lowers degree. Its degree-k diagonal is
`-lambda_k`, where `lambda_k = c*binom(k,2)+r*k`.

The coordinator checked the grade-lowering induction for the degree-n+1
annihilator, and supplied a separate analytic exponential bridge. Evaluated
Lagrange factors sum to the identity and intertwine the matrix with scalar
multiplication. Exponentiation preserves that relation. Consequently the
finite spectral polynomial equals the actual matrix exponential; this
identity is proved, not assumed as an algorithmic oracle.

Degree support is preserved by the actual generator, its powers, polynomial
evaluation, and edge evolution. The pruning support theorem bounds degree
by the number of leaves in each subtree. At an adequately sized fork every
nonzero pair has a represented target, so no convolution term is truncated.
The cost recurrence telescopes the cubic-by-cubic convolutions and bounds
the sum of edge fourth powers. Retained completed siblings have disjoint
leaf sets, giving the cubic memory bound. These are arithmetic/space
envelopes, not a polynomial bit-complexity claim for exact transcendental
output or for full topology enumeration.

## Original posterior-calculation objective

The first implementation evaluated probabilities conditional on species
ages. Review identified prior integration as necessary to address the
original question more fully. The final construction expands the actual
pruned vector into finitely many signed exponential terms in shared
species waiting times. Independent exponential waits integrate each term
by a product of rational Laplace factors. Actual improper integrals,
integrability, and the finite product/sum rules are included in Lean.

The published 2021 Appendix 1.1 was inspected directly. Its four-taxon
waiting rates are `4 beta`, `3 beta`, and `2 beta`; the balanced topology
averages its two rankings. The generalized implementation uses the
corresponding finite ranked-history prior. It distinguishes multiplying
prior-marginal site probabilities (the Lily convention) from integrating a
product over shared species ages (ordinary shared-age Bayesian evidence).
Neither symbolic expansion nor enumeration of all topologies is claimed
to remain polynomial in the number of taxa.

## Independent exact prior oracle

The coordinator wrote and ran `checks/independent_prior_check.py`. It uses
labeled gene partitions, retaining zero-charge lineages, and positive
exponential-race resolvents. It does not use count compression, the spectral
interpolant, or the symbolic edge expansion.

Exact agreement holds for every nucleotide-permutation class in four
tables: a three-taxon tree (5 classes), both four-taxon shapes (15 classes
each), and a five-taxon tree with heterogeneous population rates (51
classes). The respective Fourier coefficient counts are 16, 64, 64, and
256. All compared probabilities are positive.

A separate two-site calculation uses two independent labeled gene processes
sharing the same species waiting times. Its exact probability is
`1227/4014080`, matching symbolic multiplication before integration. The
product of the two prior-marginal site probabilities is instead
`1025/3145728`. This check specifically detects exchanging multiplication
and integration. Ranked-history counts for 2 through 5 taxa are
`1,3,18,180`; rooted-topology counts are `1,3,15,105`.

## Formal and implementation boundaries

The standard MSC sampling-consistency argument, neutral zero-charge
erasure, and conditional Fourier interpretation identify the finite
generator with the biological probability model. The paper explains these
steps; the Lean library does not construct the full stochastic genealogy
probability space. Its actual-generator, pruning, spectral, support, cost,
and age-integral targets are distinct from that external interpretation.

The source was reviewed against Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. A second research agent independently
reviewed the mathematical and source bridges. The pinned full build, all 33 original target axiom audits and both Lean and NanoDa Comparator kernels pass. A complete audit covers 965 library and independent Solution declarations, with only `propext`, `Quot.sound` and `Classical.choice` as dependencies. Specialist endorsement and external submission remain pending.


## Integration source and compiler review

All 92 original theorem headers are preserved after escaping the reserved identifiers `λ` and `hλ`; `Defs.lean` and the comparator configuration are byte-identical to the archived PR. Proof repairs normalize finite products/sums, retain recursive call boundaries during rewriting, and use the pinned Mathlib matrix-exponential transparency convention. The challenge generator now finds the top-level theorem assignment instead of cutting at a named argument, and removes only the 33 configured target proofs while retaining all 59 supporting proofs. No target or model was weakened.

The published Richards–Kubatko PDF was re-read directly at Section 2.5, page 12 and its Yule prior at Section 2.4. Crossref and the bioRxiv primary API confirm the title, author, date and abstract of SVDquintets (doi:10.1101/2022.06.01.494348): it reports JC/MSC five-species probabilities with a relaxed clock. That prior five-taxon calculation remains credited; the full preprint was not available in this refresh. The bounded screen did not identify a published arbitrary-n algorithm with the stated polynomial conditional bound and exact arbitrary-n Yule calculation. The complete unpublished contribution remains Claimed.

Exact checks were rerun: normalized 1,024-entry five-taxon and 4,096-entry six-taxon tables, annihilators through capacity ten, six leaf marginalizations, 105 rooted five-taxon posterior weights, independent labelled-genealogy checks on 86 canonical patterns and a shared-age two-site calculation. The positive interval matches a separate 100-digit two-taxon formula. The static and executable checks do not extract or verify the Python implementation.
