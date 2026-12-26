# Question status: Claimed

## Original question

Catalogue ID: `richards2021.1`, Richards and Kubatko (2021), §2.5, p. 12.

> Calculate the full set of site pattern probabilities for 5-taxon species trees (and beyond), which would allow full posterior probabilities of 5-, 6- or n-taxon species trees to be computed directly instead of assembling triplets or quartets.

## Established

The manuscript claims an exact arbitrary-taxon JC69/MSC site-probability algorithm with (O(n^6)) conditional real-arithmetic work and (O(n^3)) working memory per specified pattern. It permits population-specific positive coalescence and mutation rates, includes the unbounded ancestral population, and explicitly constructs the literal observed-base probability.

A finite exponential expansion integrates species ages under arbitrary independent positive exponential waiting rates, including the published Lily prior (gamma_j=(n-j+1)eta). Enumeration and averaging of compatible rankings give the complete finite rooted-topology posterior under the published convention. Multiplying conditional site expansions before integration also gives exact common-age evidence for independent genealogies. These are implemented, with full five/six-taxon conditional tables and a full 105-topology five-taxon posterior checked exactly.

This closes the requested computational existence problem in the original JC setting. The fixed-parameter polynomial algorithm strengthens that answer beyond an enumeration of gene histories.

## Scope and remaining work

The entire (4^n) output table, the number of species topologies, the symbolic age integral and the common-age alignment expansion can be exponentially large. No polynomial bound is claimed for those stages or for rational bit complexity. Independent-site likelihoods do not describe several linked sites sharing one gene tree. General non-JC substitution processes, migrations and networks are outside the stated result.

The stochastic JC/Kingman interpretation uses standard character identities and sampling consistency; the Lean draft formalizes the explicit finite recurrence and its subsequent algebra and integrals, not a construction of random genealogies. The Python implementation is checked but not formally verified as executable code.

The pinned full build, all 33 original target axiom audits and both Lean and NanoDa Comparator kernels pass. A complete audit covers 965 library and independent Solution declarations, with only `propext`, `Quot.sound` and `Classical.choice` as dependencies. Human specialist review, exhaustive prior-art review and external submission remain outstanding. The unpublished complete theoretical answer remains Claimed.

All 92 original theorem headers are preserved after escaping the reserved identifiers `λ` and `hλ`; `Defs.lean` and the comparator configuration are byte-identical to the archived PR. Proof repairs normalize finite products/sums, retain recursive call boundaries during rewriting, and use the pinned Mathlib matrix-exponential transparency convention. The challenge generator now finds the top-level theorem assignment instead of cutting at a named argument, and removes only the 33 configured target proofs while retaining all 59 supporting proofs. No target or model was weakened.

## Work decision

The original computation is claimed solved within its stated model. The package is ready for external mathematical and formal review. Further work should focus on practical scaling or broader models rather than adding routine local lemmas to this question.
