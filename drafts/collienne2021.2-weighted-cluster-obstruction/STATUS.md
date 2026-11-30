# Status: Partial

**Question:** `collienne2021.2` — classification of the weighted RNNI cluster property
and its relationship with shortest-path complexity.

**Established in this draft:** for every `rho > 1`, the cluster property fails even
in its weak existence form. For every `k >= 1`, an explicit pair on `k+3` taxa has
shared-cherry preserving minimum `k(1+rho)` and an unrestricted `2k+2`-NNI path.
Taking `k(rho-1)>2` forces every shortest path to break the shared cherry. The
additive penalty from preservation can be arbitrarily large. An exact finite-size
multiplicative bound is also proved.

**Credited prior results:** the cluster property at `rho=1`; FindPath can fail when
`rho != 1`. The primary-source 2020 talk's small-positive-weight hardness condition
is input-size dependent; this package makes no new complexity claim.

**Remaining:** cluster-property classification for `0 < rho < 1`; any new fixed-weight
complexity result; minimal witness taxon counts; exact unrestricted distances for
the displayed family.

**Formal status:** complete source-reviewed Lean drafts, not compiled. All numbered
paper claims have matching targets in the independent Palomar Challenge/Solution.
No proof holes occur in proof-bearing files; Challenge alone has 16 intentional
placeholders. Runtime axiom audit, kernel verification, Comparator and NanoDa remain
unexecuted. Metadata schema, definition/header correspondence, and exact independent
checks passed. Palomar package prepared; no external submission or acceptance.
