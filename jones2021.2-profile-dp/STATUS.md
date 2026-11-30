# Status

**Claimed.** This draft proposes an explicit FPT algorithm answering
`jones2021.2`, using response profiles on the original display graph without a
kernel-reduction stage.

## Established in the draft

- An exact max-min formulation of directed parsimony distance.
- Finite response families that preserve the global order of the maximizing
  and minimizing choices.
- Exact transition identities for joins, both kinds of forgotten vertices,
  edge-cost shifts and boundary reindexing.
- Safe compression by normalized profile and largest offset; inductive
  evaluator correctness, optimum preservation and retained-witness
  attainability.
- A degree-three response-span bound and an explicit finite record bound.
- A full-distance parameter calibration using published state, TBR and
  display-graph treewidth bounds.
- An executable exact core, maximizing-character recovery, checked auxiliary
  certificates and independent exhaustive comparisons on small trees.

## Prior results and limits

FPT algorithms were already known, including reduction- and logic-based
approaches. The manuscript claims the requested explicit non-kernel recurrence,
not the first FPT classification. See `RESEARCH.md` for the repository audit,
primary sources and the limits of the novelty search.

The implementation does not include the classical FPT decomposition algorithm
or the agreement-forest approximation subroutine. A heuristic default order
and an exact unrestricted fallback make the supplied program usable without
them; neither default is advertised as having the theoretical parameter bound.
No practical advantage over existing solvers has been established.

The mathematical proof and Lean source have been reviewed by agents. Lean,
the runtime axiom audit, Comparator and NanoDa have not been executed. The
finite response-program theorem is formalized as a draft; graph-decomposition
translation, published structural bounds, complexity-machine semantics and
Python refinement are explicit external interfaces. The draft is not a
kernel-verified solution of the entire phylogenetic algorithm.

## Remaining work

Run the pinned formal project and independent Comparator checks, repair any
elaboration issues, and obtain independent mathematical review. A subsequent
formalization can close the graph-to-program interface. Algorithmic research
can reduce the profile count, exploit color symmetry and evaluate larger
instances against established exact solvers.
