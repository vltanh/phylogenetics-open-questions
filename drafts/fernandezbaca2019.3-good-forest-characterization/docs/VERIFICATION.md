# Verification of the revised package

Status **Claimed**. All 26 Solution targets passed the pinned Lean build and axiom audit.

The existing static checks passed 8,273 unweighted graph/marking cases,
8,273 weighted cases, and 86 set-cover systems. The online-reduction checker
passed 700 monotone weighted snapshots from 100 marked graphs, comparing the
projected gadget MSF against exhaustive enumeration of the original graph's
spanning forests. It also checked 100 rooted-triple families, including the
two-ones/one-zero preprocessing condition.

The finite checker rebuilds a static MSF at each step. It verifies the
reduction and objective, not the runtime of an implementation of decremental
MSF. The stated `O(M log² M)` bound invokes the published Holm–de Lichtenberg–
Thorup (2001), Theorem 6, with at most `3|E|` deletions on the expanded graph.

The source audit matches all **26** library, Challenge, and Solution theorem
signatures; the proof library and Solution contain no admitted proofs or new
axioms. Metadata validates against the official v0.4 schema. Source review
covered the actual graph incidence sum, binary degree cases, parent-frontier
bridge, copy optimization, and rooted-triple cut arguments. The Challenge
imports pure definitions, not the proposed proof modules.

The parent-frontier invariant identifies the known input-tree parent of every
live edge and excludes a marked child while that edge survives. The proof
that BuildNT maintains that invariant is in the paper's algorithm semantics;
given the invariant, the actual graph cost bridge is proved in Lean source.
The simple-gadget cut/contraction proof is also in the paper. The complete
BuildNT program, the published MSF data structure, and computational-complexity
machine models are outside the formal program-refinement scope.

The compiled library and Solution use only `propext`, `Quot.sound`, and `Classical.choice`
for the audited targets. Comparator and NanoDa remain unrun.
The seven-page manuscript was rendered twice; all pages were inspected and
the final rendering has no undefined references or overfull boxes.
