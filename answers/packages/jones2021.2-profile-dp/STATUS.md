# Status

**Verified algorithmic core.** The manuscript gives an explicit FPT algorithm answering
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

The pinned Lean build, compiled axiom audit and sandboxed default-kernel
Comparator replay passed for all 19 original targets. The manuscript proves
the graph-decomposition translation and complexity bound using the credited
structural theorems. The Python implementation and its witness recovery are
covered by independent executable checks.
