# Credits and draft proof status

Ari Löytynoja and Michel C. Milinkovitch posed the extension. Goldman, Thorne and Jones provided background on structure-specific phylogenetic evolutionary processes. Jimin Pei and Nick V. Grishin developed MUMMALS. Felsenstein and Churchill's rate-state HMM used the persistence-and-redraw transition. The-Anh Vu-Le directed the draft, with proof, software and Lean assistance from OpenAI Codex.

| Declaration | Remaining formal proof |
| --- | --- |
| match_total | Use both branch row sums and the ancestral distribution. |
| match_marginal | Sum the other child out and use stationarity. |
| forward_reset | Separate the diagonal and common redraw terms. |
| backward_reset | Separate the diagonal and weighted reset average. |
| viterbi_reset | Bound and attain the maximum across the two alternatives. |
| grid_equivalent | Induct on the consumed-prefix fuel. |
| path_sum_exact | Partition finite path sums by their final move and class. |

The manuscript's backward and Viterbi recurrences are covered by the respective transition identities and the prefix/suffix arguments, with the full forward path normalizer stated explicitly. The finite checker verifies paths and posterior state masses directly. Compilation and Comparator were deferred.
