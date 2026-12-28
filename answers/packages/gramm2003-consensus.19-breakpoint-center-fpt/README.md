# Breakpoint Center is fixed-parameter tractable

**Status: Claimed mathematical solution with six kernel-checked finite-set lemmas.**
Catalogue: `gramm2003-consensus.19`, Gramm (2003), §7.5, question 3, p. 135.

The decision problem on an arbitrary number k of signed single-chromosome permutations
of n distinct genes, with target maximum breakpoint distance d, has a constructive
exact algorithm using O(max(3,4d)^(2d) poly(n,k)) time for d ≥ 1 (d=0 is immediate).
The same search covers ordered and unordered unsigned linear permutations and the
circular conventions described in the paper. The original signed convention
includes two fixed end markers and identifies a reversed, sign-inverted adjacency.
No restriction on the number of genomes is used.

* [Paper](docs/paper.md): statements, proof, algorithm, literature and verification boundary.
* [Independent executable implementation and oracle checks](checks/verify.py).
* [Lean project](lean/): finite-set lemmas for the exact branch rules, including
  the cardinality obstruction, completion bound, degree branch and termination budget.
* [Palomar files](lean/palomar/BreakpointCenter/): Challenge, Solution, metadata,
  and Comparator configuration for the six finite-set lemmas. The graph
  construction, full search, and runtime are proved in the paper.
* [Prior-work screening](SOURCES.md).

Reproduction: `python3 checks/verify.py`. The reference implementation was tested against
enumeration of every candidate genome on 1,620 deterministic-seed random instances,
including signed fixed-end and unsigned linear cases. The Lean project builds on
its pinned toolchain. All six Solution targets depend only on the standard
axioms `propext`, `Classical.choice`, and `Quot.sound`. Comparator and NanoDa
replay remain pending.

The scope excludes the separate three-input hardness conjecture. The research
draft has received an integration review and remains pending peer review.
