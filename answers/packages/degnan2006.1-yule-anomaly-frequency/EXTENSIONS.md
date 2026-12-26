# Stochastic interpretation and finite-rate frequency theorem

This companion records the mathematical model bridges used by the paper. They are hand proofs, not additional Lean verification claims. The paper's numbered theorems are exactly the conditional algebra, finite ranking-list recurrences, and weighted moment inequality supplied in Lean.

## Full MSC path comparison

Use one gene lineage per species, a rooted binary species tree with a common coalescent clock, and pairwise coalescence rate one. Let `H` be the span from the youngest species divergence to the root, `C = choose(n,2)`, and

\[
B=\sum_{e\text{ below root}}\binom{n_e}{2}t_e,\qquad D=CH-B.
\]

For every gene topology `G`, its unrestricted Kingman probability is `p*(G)=r(G)/Z_n`, where `r(G)` counts valid labeled rankings and `Z_n=∏_{j=2}^n choose(j,2)`. The MSC probabilities satisfy

\[
e^{-B}p_*(G)\leq P_S(G)\leq e^Dp_*(G).
\]

The lower bound uses the event of no merger below the root. Its probability is `exp(−B)`, and all `n` lineages then enter a single root population.

For the upper bound, compare the MSC and an unrestricted Kingman process started at the youngest species divergence, on the same labeled merger sequence and merger-time reference measure. On each allowed MSC path, every specified merger has rate one in both models. The ratio of path densities is the exponential of the integrated difference of total merger rates. At any time that difference is the number of cross-population pairs, `∑_{i<j} k_i k_j`, where the `k_i` are current lineage counts. The corresponding initial descendant counts `n_i` satisfy `0≤k_i≤n_i`, so the difference is at most `∑_{i<j} n_i n_j`. Its integral is `CH−B`. Forbidden paths have MSC density zero. After the root the rates agree. Integrating over paths giving `G` proves the result.

Combining the bounds gives the sufficient certificate

\[
CH<\log\frac{r(G)}{r(S)}\quad\Longrightarrow\quad P_S(S)<P_S(G).
\]

In particular choose a maximum-ranking rival, with count `M_n`. This compares full `n`-taxon topology probabilities; it uses no inheritance claim from an induced anomalous quartet.

The finite identities `withinPairs+crossPairs=choose(total,2)`, monotonicity of cross pairs, the exponential comparison, and the implication from the density bounds are Lean theorems. The stochastic path space and integration are not formalized.

## Stopped Yule law

Start a pure-birth process with two root lineages, per-lineage birth rate `λ>0`, and stop upon first reaching `n` tips. In each epoch with `j` lineages, the waiting time is `Exp(jλ)` and the lineage chosen to split is uniform, independently of that time. Thus the shape is independent of

\[
H=\sum_{j=2}^{n-1}E_j,\qquad E_j\sim\operatorname{Exp}(j\lambda).
\]

This sum has the distribution of the second largest of `n−1` independent `Exp(λ)` variables. Its increasing order-statistic spacings have rates `(n−1)λ,...,λ`; omit the final spacing of rate `λ`. Therefore

\[
\Pr(H<t)=\Phi_{n-2}(e^{-\lambda t}),\qquad
\Phi_m(z)=(1-z)^m(1+mz).
\]

The CDF follows by requiring at most one of the independent variables to exceed `t`. The order-statistic and Yule process identifications are hand bridges. The CDF polynomial identity, derivative, monotonicity, and rational enclosures are Lean theorems.

## Ranking distribution and lower bounds

With plane shapes, each ranked history has probability `1/(n−1)!`; a shape with `r` rankings consequently has probability `r/(n−1)!`. The recursively defined list `counts (n−1)` has one entry for each plane shape. Lean proves that its total is `(n−1)!`, as well as the recurrences for its maximum and squared sum. Interpreting those lists as shapes yields

\[
M_n=\max_{1\leq k<n}\binom{n-2}{k-1}M_kM_{n-k},\qquad
A_n=\sum_{k=1}^{n-1}\binom{n-2}{k-1}^{2}A_kA_{n-k},
\]

and `μ_n=A_n/(n−1)!`. An equivalent exact ranking histogram satisfies

\[
\pi_n(h)=\frac1{n-1}\sum_{k=1}^{n-1}
\sum_{\binom{n-2}{k-1}ab=h}\pi_k(a)\pi_{n-k}(b).
\]

Shape–height independence and the sufficient certificate give the exact certificate mass

\[
L_n(\lambda)=\sum_{h<M_n}\pi_n(h)
\Phi_{n-2}\!\left((h/M_n)^{\lambda/\binom n2}\right)
\leq\Pr(\mathrm{AGT}).
\]

This is not an exact expression for actual anomaly frequency. It increases with `λ` and tends to `1−π_n(M_n)`. The latter high-rate lower bound is prior work of Kim–Rosenberg–Degnan (2020), DOI [10.1093/molbev/msz305](https://doi.org/10.1093/molbev/msz305).

For any integer `1≤K<M_n`, the pointwise inequality

\[
(K+1)h\leq Kh\,\mathbf1_{h\leq K}+h^2
\]

gives `P(r≤K)≥max(0,1−(μ_n−1)/K)`. Therefore

\[
\Pr(\mathrm{AGT})\geq
\max\{0,1-(\mu_n-1)/K\}\,
\Phi_{n-2}\!\left((K/M_n)^{\lambda/\binom n2}\right).
\]

The finite weighted inequality underlying this application is the paper's Theorem 3 and Lean's `moment_certificate`. It requires no stochastic axiom. The interpretation as the displayed model probability uses the separate bridges above.

## What remains open

This is a quantitative partial answer to the 2006 question. Exact actual anomaly frequency, realistic demographic calibration, other conditioning conventions, and birth–death extensions remain open here. The full histograms are not claimed polynomial-time. The two moment/max tables use O(n²) integer arithmetic operations; a polynomial-size threshold grid and finite rational enclosure refinement give a scalable certified lower-bound procedure. Lean elaboration, kernel checking, and comparator execution are still deferred.
