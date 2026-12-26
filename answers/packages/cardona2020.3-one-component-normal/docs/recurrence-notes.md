# General recurrence: completed continuation

The previously exploratory three-parameter recurrence is now proved for all nonnegative parameters in `lean/OneComponentNormal/Scalar.lean`. The earlier labelled-profile obstacles are complete:

1. `Recurrence.lean` gives the disjoint root decomposition and exact labelled arithmetic recurrence, against an independent finite-set specification.
2. `Relabel.lean` proves normalized relabelling bijections, simultaneous renaming of disjoint single/double label sets, cardinality compression and the all-taxon binomial factor.
3. `SplitCount.lean` groups leaf splits by cardinality, anchoring the least ordinary label.
4. `MarkSplit.lean` proves explicit inverse mark-location encodings and groups weighted sums into three binomial factors.
5. `MarkProfiles.lean` identifies the left and right single/double profiles exactly.
6. `Scalar.lean` combines these results into the full three-parameter recurrence.
7. `ScalarDP.lean` proves correctness of a total integer-parameter evaluator, with sufficient fuel `2o+s+2d`; `scalarNetworkCount` uses fuel `2n` and equals the independently specified all-taxon count for all `n,k`.

The Python scalar implementation memoizes the proved recurrence using exact integers. An independent labelled evaluator and edge-insertion enumerator agree on the recorded tests. Lean verifies the reference evaluator, not Python execution, a memoization strategy or machine-cost bounds.

Remaining foundational work is the direct Lean graph-to-core equivalence. The manuscript identifies the published external representation used to interpret core counts as network counts. Additional directions include verified memoization and cost analysis, asymptotics, and explicit structural formulas for further families.

## A concrete next boundary target

The proved recurrence suggests the following sharper target with two ordinary leaves and pending single marks:

\[
B(s,d)=F(2,s,d)=s!(d!)^2\binom{2d+s+2}{s}.
\]

This extension is **not formalized** and is not a result claimed by the paper. Its prospective proof is explicit: a core with two ordinary leaves has a stem chain above one fork and two chains below it. Double labels must occur once on each lower chain. Partition the single labels into the stem and the two lower chains. If the lower chains receive `i` and `j` single labels, their orders give

\[
s!\sum_{i,j\ge0,\ i+j\le s}
\frac{(d+i)!}{i!}\frac{(d+j)!}{j!}.
\]

Vandermonde convolution followed by the hockey-stick identity gives the displayed candidate `B(s,d)`. Its `s=0` specialization is the verified theorem in the paper. A Lean proof would still need the full three-chain classification, the disjoint label-partition/cardinality argument, and the binomial summation.

At three ordinary leaves, the root has a one-leaf side and a two-leaf side. Choosing the isolated ordinary label and the `s` reticulation labels crossing the root suggests

\[
F(3,0,k)=3\sum_{s=0}^{k}\binom{k}{s}s!B(s,k-s).
\]

This would determine the entire next row `k=n-3` after multiplying by `choose(n,3)`. It is also unformalized. Direct arithmetic checks found agreement with the proved recurrence on all 36 profiles `0≤s,d≤5` in the two-leaf formula and all seven profiles `0≤k≤6` in the three-leaf formula. These arithmetic comparisons do not replace proofs of the proposed closed forms; neither extra formula is claimed as a formalized result.
