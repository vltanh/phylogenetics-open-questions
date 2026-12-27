# Contact edges and borrowing events

Run `lake build` from this directory. Comparator accepts the
[Solution](palomar/LoanCriteria/Solution.lean) against the independent
[Challenge](palomar/LoanCriteria/Challenge.lean) with Lean, NanoDa
and verified Con-Ron. The library and Solution use only propext,
Classical.choice and Quot.sound.

The forest construction routes each nonroot along a shortest path to
a root. Unmatched roots correspond bijectively to absent states.
The finite examples use ordered edge sets, necessary conditions on
contact paths and explicit witness histories. The weighted result
quantifies over every positive multiplicity.

The normalization of displayed trees, the algorithmic complexity
bounds and the argument for fewer than five languages are manuscript
results.
