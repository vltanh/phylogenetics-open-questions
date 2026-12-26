# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` in `lean/`. The independent Challenge and Solution are specified by the following comparison configurations.

- `lean/palomar/EvenFive/comparator.json`

The theorem finite_even_subsets compares the number of k-leaf selections inducing the even pattern in a binary host with that in an even host of the same size. Theorems masks_all, selections_iff and selections_count identify subsets and the recursive count. The theorem even_existence constructs a host at each positive size. The theorem five_optimal_subsets characterizes equality for five leaves. The paper gives the bijection for child swaps.
