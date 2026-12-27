# Lean statement audit

| Manuscript | Declaration | Scope |
| --- | --- | --- |
| Equation (1) and the Fitch recurrence | `fitch_is_ancestral_min` | Recursive rooted ancestral cost with unit edge changes |
| Lemma 1 | `reachable_iff`, `reachable_together` | Exact directed-set reachability and simultaneous realization |
| Theorem 2 | `localSupport_eq_support` | Equality with the semantic support of the full score |
| Theorem 3 | `factorization`, `factor_minimizer`, `eliminate_one` | Score equality, transfer of minimizers, and attainment of the local min-sum step |

The paper's unrooted scaffold is a Mathlib simple graph with the tree property. An auxiliary root is inserted on the edge incident to a designated observed leaf. At a vertex, a binary tree on ports other than the designated parent port encodes an unrooted resolver. Child orders can duplicate a choice without changing its score or its support. Branches recurse on a fuel bound equal to the number of scaffold vertices. Leaves have fixed character states and may carry arbitrary unused character values at other scaffold vertices.

The manuscript proves the correspondence with contractions, the finite-message induction, and the elimination algorithm and its bit-cost bounds. In Lean the Fitch bridge, both directed-set results, the support equivalence, the factor identity and the elimination step are unfinished. A formal bridge from actual unrooted graph contractions to the port product and a machine-cost model for the treewidth corollary remain outside the draft. Lean and Comparator were deferred, so the file's proofs and elaboration are unverified.

Challenge and Solution contain independent copies of the definitions and theorem statements and use only Mathlib. The Solution is a draft with the same six unfinished proofs. The archive is a standalone source snapshot with an Apache-2.0 license.
