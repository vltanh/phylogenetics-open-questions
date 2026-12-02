# Draft Lean and Palomar source

Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned. Lean and Comparator compilation were deferred. The eight Solution targets have unfinished proofs, and the definitions contain no placeholders or project axioms.

- Equations (1)–(4) use finite labelled sites and canonical least-site representatives for each partition. The draft states the weighted recursion, occupied-count marginal, triangular shape and positive single-category probability. The Dirichlet integrals and finite linear inversion are manuscript arguments.
- The conditional prior targets model the continuation weights from equations (5) and (6), their normalizer and telescoping product. The assembly of a conditional partition and the continuous mark measure are proved in the manuscript.
- The posterior targets are the reversibility identity for positive-likelihood densities and the pointwise full-refresh lower bound. Integration to a probability-kernel bound and construction of the CAT pruning likelihood remain manuscript arguments.

Paired statements, Comparator settings and metadata are in `lean/palomar/DirectProfileCount/`. The standalone archive includes those files, the manuscript and exact checks.
