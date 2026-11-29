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
