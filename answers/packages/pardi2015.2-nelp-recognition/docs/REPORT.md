# Scope and verification

## What determines a class

The [source model](https://doi.org/10.1371/journal.pcbi.1004135) assigns each arc a finite nonempty set of positive lengths. Choosing a different value on the same route can produce a different weighted path. Root stems survive display. In this model leaf depths and pairwise common-prefix depths encode the entire rooted tree. An enabled pattern in a host gives such a tree by compatibility. The graph of all enabled options can have isolated or unused slots. The proof of sufficiency takes a union of witnesses, so it uses no assumption that arbitrary assignments are networks.

## Completeness

A nonroot internal vertex in a funnel-free realization has branching paths to leaves. An arm ending at the specified taxon can be spliced into a disjoint pair at its last intersection. Consequently all internal prefix depths on the way to a tip occur among its observed pair depths. This bounds witness sizes and supplies a finite alphabet of lengths. Suppressing funnels and merging parallel arcs preserves the signature by the published canonical reduction.

The Boolean decision concerns the exact signature. Requiring an embedding of every target alone would permit extra trees. Negative clauses rule them out. At the first feasible size the least assignment contains exactly the union of any choice of witnesses. Unused slots would contradict minimum size.

## Missing data and noise

A single observation is a feasible prediction. Any strictly better or equally good prediction must match an observation. Keep one witness per match. Each retained length is bounded by an observed tip depth. Preserving comparisons between all subset sums and observations preserves both the number of distinct predictions and the number of matches. The rational sampling proof includes equality faces. Sampling only open cells could destroy exact matches.

The global grid can be impractical. The test program checks its constituent sampling and Boolean operations, direct switching enumeration, the one-taxon boundary and examples with known optima. A supplied dictionary may exclude a global minimizer. The tests do not certify the Python implementation.

## Path collisions

The caterpillar reduction encodes subset choices as edge lengths. The transfer of NP-completeness uses [Woeginger and Yu](https://doi.org/10.1016/0020-0190(92)90226-L) and the [positive integer formulation](https://doi.org/10.4230/LIPIcs.ESA.2019.73). The pseudopolynomial algorithm uses a common root prefix to reduce to root paths. Its multiplicities saturate at two. The Python witness implementation records predecessor pointers.

## Formal scope

Lean verifies path extension, visible depths, bounded witness unions, exact encoding of restricted displays, Boolean elimination, representative recovery, rational sampling, score transport and finite minimization. The proof uses Pardi and Scornavacca's canonical reduction. Tree coding, host numbering, minimum-size assembly and the transition from arc subsets to the score theorem are manuscript arguments. Lean checks the arithmetic reduction and saturated recurrence for NELP. Source complexity results, running times and Python code are external.

See the [target map](FORMALIZATION.md) and [kernel receipt](../checks/kernel-verification.json).
