# Anomaly zones for minimizing deep coalescences on rooted species trees

The-Anh Vu-Le

This guide gives the decision procedure and the reduced five-leaf zone. The [article](paper.pdf) contains the proofs, the exact sign certificate, illustrations and the quantitative extension to larger trees. Its [source](paper.tex) and [proof map](FORMALIZATION.md) use common statement labels.

## Expected costs from a compressed population state

Fix a rooted binary species tree $S$ with leaves $X$ and one sampled lineage per species. A branch of length $t$ has survival $q=e^{-t}$, with $q=0$ at the root. For a nonempty target $A\subseteq X$ let $K_A(g)$ be the number of maximal subtrees of a rooted binary gene tree $g$ lying wholly in $A$. The MDC contribution of the clade $A$ is $K_A(g)-1$. If $w(A)$ denotes its expectation, every candidate $T$ has expected cost

$$
 F_q(T)=\sum_{A\in\mathcal C(T)} w(A),
$$

where $\mathcal C(T)$ consists of its internal clades. The root contributes zero.

An active gene lineage is pure if all its leaves are in $A$. Record the number $a$ of pure lineages, the number $b$ of other lineages and the number $c$ of completed pure subtrees in those other lineages. The state starts at $(1,0,0)$ for a leaf in $A$ and $(0,1,0)$ otherwise. At each species split add the child states, multiplying their probabilities. The next unordered pair gives the following transitions, omitting zero multiplicities.

| Pair | Multiplicity | New state |
| --- | --- | --- |
| Pure with pure | $\binom a2$ | $(a-1,b,c)$ |
| Pure with other | $ab$ | $(a-1,b,c+1)$ |
| Other with other | $\binom b2$ | $(a,b-1,c)$ |

For $k=a+b$ write $\lambda_j=\binom j2$. The weight of any prescribed sequence of $r<k$ pair mergers in this population is

$$
 L_{k,r}(q)=\sum_{i=0}^r
 \frac{q^{\lambda_{k-i}}}{\prod_{0\le j\le r,\ j\ne i}(\lambda_{k-j}-\lambda_{k-i})}.
$$

This follows by convolving the exponential holding factors. Multiply by the event multiplicities along each path, sum over $r$, and group equal resulting states. At the root the expected value of $a+c-1$ is $w(A)$. The computation uses the entire species tree for every $A$.

## Anomaly and tie tests

Put $M(A)=0$ on singleton sets and otherwise compute

$$
 M(A)=w(A)+\min_{\varnothing\ne B\subsetneq A}
        \big(M(B)+M(A\setminus B)\big).
$$

A minimizing split with minimizing children attains the minimum. A strict anomaly occurs precisely when $M(X)<F_q(S)$. To distinguish ties, let $C_l,C_r$ be the costs in the left and right subtrees at each internal node of $S$ with leaf set $A$. Compare $C_l+C_r$ with every sum $M(B)+M(A\setminus B)$. A smaller competing sum gives an anomaly. If no such sum exists, equality for a different unordered split anywhere gives an optimal tie. Otherwise optimality is unique up to exchanging children. Retaining the minimizing splits recursively recovers all minimizers.

The transition powers and denominators show that every contrast $D_T=F_q(T)-F_q(S)$ is a rational polynomial in the survival parameters. Their signs give a finite semialgebraic partition recording exactly which candidates beat or tie $S$. Varying one branch above $m$ leaves restricts each contrast to powers $\binom j2$ for $1\le j\le m$. Descartes' rule gives at most $m-1$ positive roots for each nonzero contrast. Along a cherry edge the comparisons are affine, so both ordinary and unique optimality occur on intervals, possibly empty.

## A local test can fail

Take $S=(((a,b),(c,d)),e)$ with survival $x,y,z$ on $ab,cd,abcd$. Order the cherries so $x\le y$. Put $N=(((a,b),e),(c,d))$ and $R=(((a,b),d),(e,c))$. Their respective contrasts $J$ and $P$ satisfy

$$
\begin{aligned}
540J={}&540(1-z)-y(90z+120z^3)+x(360-270z-90z^3)\\
 &+xy(60+108z-20z^3-19z^6),\\
540P={}&1080-360z-y(540+270z+120z^3)+x(360-180z-30z^3)\\
 &+xy(-150+108z+40z^3-19z^6).
\end{aligned}
$$

Every different topology has positive contrast or contrast at least $\min(J,P)$. This can be checked by comparing each polynomial with zero and with the displayed contrasts and their cherry exchanges, using tensor Bernstein coefficients on the cube. Both displayed contrasts occur. The global optimum is $F_q(S)+\min(0,J,P)$. A negative, zero or positive value of $\min(J,P)$ gives a strict anomaly, optimal tie or unique optimum respectively. Strict optimality against every rooted nearest-neighbor interchange is equivalent to $J>0$. The exact region where this local test misses a strict anomaly is $J>0>P$.

For fixed $0<x\le y<1$ both comparisons are strictly decreasing in $z$. There is a unique zero $a$ of $\min(J,P)$ and a unique zero $b$ of $J$ in the unit interval. Then $a\le b$. Global recovery is unique for $z<a$, tied for $z=a$ and lost for $z>a$. The local test misses a strict anomaly exactly for $a<z<b$, which occurs for some $z$ precisely when $P(x,y,b)<0$. At fixed $z$, if $(x,y)$ gives an optimum, every $x\le u\le v\le y$ with $x<u$ or $v<y$ gives a unique optimum.

The [example](../examples/local.json) has $x=7/10$, $y=99/100$ and $z=9/10$. Here $J=1668441817/60000000000$ and $P=-651578183/60000000000$. Replacing $e$ by a [block of new leaves](../EXTENSIONS.md) preserves strict bounds on both gaps.
