# Arbitrary-reticulation-count exploration

This extension is unfinished and outside the paper's proved results and the Palomar Challenge.

Let `F(o,s,d)` be the intended number of canonical normal cores on fixed disjoint label sets: `o` ordinary leaves, `s` marks occurring once and `d` occurring twice. Repeated marks must be incomparable. The candidate recurrence in `checks/verify.py` is

\[
\begin{aligned}
F(o,s,d)={}&[o=1,s=d=0]+sF(o,s-1,d)\\
&+\sum_{a=1}^{o-1}\sum_{b=0}^s\sum_{\ell=0}^d\sum_{r=0}^{d-\ell}
\binom{o-1}{a-1}\binom{s}{b}\binom d\ell\binom{d-\ell}r\\
&\hspace{3em}F(a,b+q,\ell)F(o-a,s-b+q,r),\quad q=d-\ell-r.
\end{aligned}
\]

Use zero for `o=0` or negative parameters. The intended network count is `choose(n,k) F(n-k,0,k)`.

A root mark uses a single label. A root fork is ordered by the least ordinary label. Choose the ordinary and single labels on that side, then the double labels wholly on each side. The remaining `q` double labels occur once on each side and increase both children's single-label counts. Both children have an ordinary leaf; no division by two is needed.

Established: independent core specification and canonicalization; exact finite-universe membership; global normality equivalence; complete extremal classification/count; agreement of this recurrence with independent insertion on 29 profiles; actual graph validation of 618 extremal cores.

Still required:

1. Construct the labelled disjoint root-decomposition equivalence, including three-way partitions of double labels.
2. Prove relabelling invariance and compression to the three cardinalities.
3. Prove fibre cardinalities and binomial factors, then equality with the independent `Core.count`.
4. Verify an evaluation order and implementation if an efficient algorithm is claimed; distinguish arithmetic-operation count from bit complexity.

Other columns in `checks/results.json` are exploratory data, not a claimed solution of the full question.

## A concrete next boundary target

The proposed decomposition suggests the following sharper target with two ordinary leaves and pending single marks:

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

This would determine the entire next row `k=n-3` after multiplying by `choose(n,3)`. It is also unformalized. Direct arithmetic checks found agreement with the implemented recurrence on all 36 profiles `0≤s,d≤5` in the two-leaf formula and all seven profiles `0≤k≤6` in the three-leaf formula. These additional comparisons use the exploratory recurrence, so they are weaker evidence than the independent insertion and graph checks accompanying the verified theorem.
