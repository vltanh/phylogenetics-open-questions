# Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

## Scope

For equal-length homopolymer rows the frozen profile allows arbitrary new columns. The exact minimum uses rational scores with G ≥ 0 and δ ≤ 2G, including negative mismatch costs. A positive metric requires G and δ strictly positive. The balanced barrier applies to sum-of-pairs scores, distinct from the COFFEE criterion used by EGMA. This gives an exact barrier for binary homopolymer blocks and illustrates when coordinated moves help. It provides no general search guarantee.

## Argument

For k below the smaller multiplicity both classes survive. Their ordered column sets give disjoint anchors. Within-class costs cover the changed versus frozen row pairs. A cross coincidence consumes a displacement in at least one class. The sign of D − 2Gk selects the unchanged witness or transfer of k smaller-class rows. At and above the smaller multiplicity the universal pair bound is attained by joining the rows. Equality in the escape criterion gives a tie.

## Executable checks

The set-partition search evaluates unrestricted singleton columns and the solver witnesses directly. It tests the first strictly improving budget against the independently minimized costs. Ordered singleton alignments give a second check via deletion of the selected rows. For longer words the dynamic program advances the frozen profile and arbitrary subsets of the editable rows. The test cases include zero gap cost, negative mismatch scores and the metric boundary.

The [source audit](checks/audit.py) checks statement synchronization, immutable dependencies, the metadata schema and the byte contents of the archive. The Python optimizer implements the explicit attaining witnesses.
