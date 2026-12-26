# Formal coverage and claim boundary

The pinned Lean build passed. All 8 Solution targets passed the axiom audit. The notes below describe the checks at initial draft preparation.
The numbered new statements of the paper are exactly the four results listed in its coverage
table. All eight public supporting/target declarations occur in the proof library, independent
Challenge and matching Solution.

## Encoded

- A parent system `P : V → Finset V`, a root, an empty root parent set, and a nonempty parent
  set at every nonroot vertex.
- A switching is an actual function choosing one member of each nonroot parent set.
- The explicit degree condition is: every original root arc remains, and every nonroot vertex
  that originally has a child retains at least one child.
- The exact necessary and sufficient local criterion: every root child has root as its unique
  parent; every other internal vertex has a child for which it is the unique parent.
- Constructive choices with a prescribed parent and choices avoiding a particular vertex.
- Finite-state word laws over arbitrary alphabets and arbitrary real transition/emission
  arrays, and their equality under a supplied bijection preserving all arrays.

## Published or elementary background, not encoded as additional Lean theorems

- A switching of a finite rooted acyclic binary network is a spanning tree: every nonroot
  vertex has indegree one and following parents reaches the unique root.
- The above degree condition is equivalent to the source's unpruned `X`-tree requirement:
  a nonroot degree is one plus its number of retained children; the root has at most two
  children; labelled leaves already have degree one; other original vertices must have
  undirected degree two or three.
- Francis–Moulton Theorem 3.5: equality of embedded spanning-tree sets determines a tree-child
  network up to leaf-fixing rooted directed isomorphism.
- A network isomorphism induces bijections of reticulation switchings and vertex assignments,
  preserving the uniform initial law, Hamming-switching probabilities, and mutation emissions.

These are used transparently to interpret and apply the formal results. No external
reconstruction claim is smuggled in as a custom Lean axiom. In particular, the submitted
Palomar targets do **not** purport to be a complete formalization of source Theorem 3.5 or
of the complete graph-level converse. The exact literal converse is a paper-level deduction
from that published theorem; the mechanized draft covers the new switching-domain step and
the word-law reindexing step.

## Verification status

Mathematical and source review, exact independent graph/probability checks, static source
synchronization and metadata/package checks are recorded in `VERIFICATION.md`.
Lean elaboration, kernel checking, runtime axiom audit, Comparator and NanoDa were not run.
