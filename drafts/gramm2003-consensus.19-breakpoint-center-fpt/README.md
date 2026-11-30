# Breakpoint Center is fixed-parameter tractable

**Status: Claimed (mathematical proof; uncompiled and partial formalization).**
Catalogue: `gramm2003-consensus.19`, Gramm (2003), §7.5, question 3, p. 135.

The decision problem on an arbitrary number k of signed single-chromosome permutations
of n distinct genes, with target maximum breakpoint distance d, has a constructive
exact algorithm using O(max(3,4d)^(2d) poly(n,k)) time for d ≥ 1 (d=0 is immediate).
This also covers unsigned linear permutations. The original signed convention
includes two fixed end markers and identifies a reversed, sign-inverted adjacency.
No restriction on the number of genomes is used.

* [Paper](docs/paper.md): statements, proof, algorithm, literature and verification boundary.
* [Independent executable implementation and oracle checks](checks/verify.py).
* [Lean project](lean/): finite-set lemmas for the exact branch rules, including
  the cardinality obstruction, completion bound, degree branch and termination budget.
* [Palomar draft](lean/palomar/BreakpointCenter/): Challenge, Solution, metadata,
  Comparator configuration. These are **not kernel-checked** and the graph
  decomposition/completion and executable complexity are still paper-level.
* [Prior-work screening](SOURCES.md).

Reproduction: `python3 checks/verify.py`. The reference implementation was tested against
enumeration of every candidate genome on 1,620 deterministic-seed random instances,
including both signed and unsigned cases. The Python script is a check, not the proof.
Lean build and Comparator replay are intentionally not claimed.

This directory is independent; it does not alter the shared catalogue or other drafts.
The separate three-input hardness question is not claimed. AI-generated research draft,
not independently peer-reviewed.
