# Status

**Claimed (answered in the literature; explicit reduction draft).**

The unrestricted question `asano2012.6` is already answered in the literature:
Jansson's author post of October 11, 2012 states NP-hardness and credits
Guillemot, Gambette, and the 1995 consecutive-ones hardness theorem. The
repository catalogue still lists it as open at base `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

This package gives a complete explicit reduction on finite inputs, including
literal network semantics, every order and threshold `k >= 1`, and the temporal,
stack-free, height-three restriction. It provides exact run identities and
reproducible exact/MILP reference implementations.

## Established mathematical scope

1. Exact row normalization.
2. Actual cluster realization by a valid simple rooted network.
3. Full per-order and existential threshold equivalence.
4. The fixed-threshold NP-completeness and `<3/2` approximation consequences,
   using the explicitly cited classical hardness theorem.
5. Exact local run-start linear constraints and Hamilton-path budget identities.

## Still open or outside scope

- Exact minimization on binary, bounded-indegree, tree-child and fixed-level
  network classes above level one.
- Approximation factors of `3/2` or larger and more efficient exact algorithms.
- Whether the particular restricted realization is independently novel.
- Formal machine-complexity semantics, a Lean reconstruction of the classical
  NP-hardness proof, and a formal refinement of the Python program.
- Lean compilation, kernel replay, runtime axiom auditing, Comparator/NanoDa,
  independent human review and external submission.

The all-purpose hardness task is closed as a literature correction. There is
no reason to spend further research time rediscovering it. Future work should
move to a specified structural restriction or another untouched question.
