# Selection and research record

## Priorities and exclusions

The request targeted untouched theoretical questions in network geometry.
Existing PRs and repository directories were screened by the coordinating agent.
`huber2015-spaces.1` was excluded because PRs #6 and #18 already address it.
The first attempted old candidates were the 2016 LST questions `.2`, `.3`, `.9`
on diameter, complexity, and isometric embedding of trees.

## Parked LST routes

- **Tree isometry:** a naive displayed-tree projection does not give a
  one-Lipschitz map. If the removed cycle edge is the axis of an adjacent-port
  swap, the resolved trees can change by more than one NNI. No isometry or
  non-isometry conclusion was reached.
- **Diameter:** a finite graph-grammar encoding might sharpen the linear lower
  bound to order `n log n`, but the needed local grammar/encoding bridge was not
  established. Merely assuming an entropy bound would not settle the source
  question. This route was parked rather than packaged as a result.
- **Complexity:** no valid hardness reduction for the LST metric was obtained.

Primary source: Huber, Linz, Moulton and Wu (2016),
<https://doi.org/10.1007/s00285-015-0899-7>. Related graph-grammar use is Francis
et al. (2018), <https://doi.org/10.1007/s00285-017-1171-0>. These works are credited,
not claimed as new results.

## Selected question: janssen2021.1

Janssen (2021), Section 3.1, asks which networks are connected by distance-1 head
moves. Definition 7 gives the exact distance convention. Lemma 4 supplies a
one-sided invariant used to prove disconnectedness. The source does not classify
the components. We restricted to exactly one reticulation, keeping the number of
taxa and all tree shapes unrestricted, and obtained the exterior-plus-core-taxa
classification.

Primary searches on 2026-11-29 for `distance-1 head moves components tier-1`,
`distance-1 head characterization`, and `head moves split node connected` found
the source paper, its thesis version, and the 2018 tail-move paper. No later
first-tier classification was located. This is a scoped search, not an exhaustive
novelty certificate. The source author has not been contacted.

Sources:

- Janssen (2021): <https://doi.org/10.7155/jgaa.00559>.
- Janssen et al. (2018), including the list of local head moves:
  <https://doi.org/10.1007/s11538-018-0452-0>.

## Established and remaining

Established in the source-reviewed Lean draft: guarded transfers, permutation
simulation, terminating flattening, exact core connectivity for every label
multiset, rooted-tree isomorphism of exterior subtrees, and the signature theorem.
The extension adds literal directed-edge operations with a genuinely fresh
vertex, its removal/reuse bijection, exact local-radius exhaustion from raw
reticulation neighborhoods, and concrete split/swap realizations. Every vertex's
in/out degrees are preserved, root reachability follows from degrees and an
increasing rank, and the resulting split and guarded swap are legal head moves.
The graph patch is extracted from actual neighbor equations; no field assumes
the desired coordinate correspondence.

Hand-proved and independently reviewed: the global one-reticulation graph
decomposition, uniqueness up to graph isomorphism, and extraction of the swap
frontier ranking from the cycle decomposition. Exact finite checking of the
complete bridge passed for all 3,056 networks through five taxa.

The arbitrary-DAG extraction route was timeboxed after the literal local bridge.
A complete proof would additionally construct the unique cycle and its disjoint
pendant trees, prove an isomorphism with the full coordinate realization, and lift
all coordinate paths with their label and exterior identifications. Merely putting
that correspondence into a certificate field would not close the gap, so no such
substitute was introduced. The swap frontier condition cannot simply be dropped:
a valid first-tier graph whose other parent is the cycle top yields a directed
cycle after the proposed swap; the independent checker includes this counterexample.

Still open in this package: arbitrary reticulation number; exact shortest paths
and component diameters; the remaining global raw-DAG bridge; compilation and all
Palomar runtime checks. The catalogue question must remain **partial**.

## Further derivations, deliberately outside the numbered paper/Lean targets

The proposed component classification gives the component-count expression

`sum_{m=2}^n binom(n,m) (2n-2m-1)!!`, with `(-1)!!=1`.

For a fixed exterior hiding `m` taxa, the core count is
`2^(m-1) m! - m (2m-3)!!`.
These follow by counting the marked exterior trees and the two unordered side
sequences with a focus. They agree with the complete small-order census. They
are recorded as hand-derived follow-up formulas, not as formalized claims in
this release. Formalizing the combinatorial bijections would make them suitable
additional targets.

The constructive normalizer uses at most quadratically many elementary moves:
exposing one forest entry uses transfers to the spare side and back, and a
focus transposition can implement arbitrary transpositions. The checker verifies
the loose `16m²` one-way bound on its finite census. A general Lean path-length
proof is not present, so this bound is not advertised as a formal result.
