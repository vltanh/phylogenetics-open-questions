# Phylogenetic diversity at a coverage target

## Abstract

Estimated expected coverage selects a depth or a mixture of depths before sampling. A field protocol can instead estimate coverage after each draw and stop at the first crossing. These designs have different laws even on a fixed marked tree. For either design we compute exact conditional moments of rooted and unrooted phylogenetic diversity (PD). A recursion that discards forbidden draws retains the probability of failure to cross. A grouped implementation uses polynomial time for bounded category abundance.

## Marks and requirements

Nipperess and Matsen [1, p. 571] ask for a coverage extension of fixed-size PD rarefaction. Chao and Jost [2] estimate sample coverage from category counts. The rooted tip-abundance curves of Chao et al. [3] use these coordinates and bootstrap uncertainty across reference samples. We condition on a nonempty reference $P$ of $n$ distinct observations. Two observations may share a category, a position, or both. Throughout, a probability of a sampling outcome holds the reference fixed unless a population law is specified.

Subdivide at each marked position and at the root when applicable. Let $l_e\geq 0$ be the length of segment $e$. Orient away from the root or from an arbitrary base point. Write $D_e$ for the marks on the distal side. Removing the segment separates its sides. A connecting path uses it exactly when its endpoints are separated. Thus the subtree from the root to the sample uses $e$ if the sample meets $D_e$. The unrooted span uses $e$ if the sample meets both $D_e$ and $P\setminus D_e$. This covers repeated marks, marks at internal vertices, the empty sample and an unrooted singleton.

Use a list $R_e$ of the required subsets in either case. For a sample $S$ let $I_R(S)$ indicate that every group in $R$ is hit. With $\Vert$ denoting list concatenation,
$$
 Y(S)=\sum_e l_e I_{R_e}(S),\qquad I_R(S) I_T(S)=I_{R\Vert T}(S).
$$
This representation permits arbitrary groups, including empty groups and repetitions.

## Fixed depth and estimated expected coverage

**Theorem 1.** Sample a uniform $m$-subset of $P$, $0\leq m\leq n$. For $B\subseteq P$ put
$$
 H_m(B,[]) = \frac{\binom{n-|B|}{m}}{\binom{n}{m}},\qquad
 H_m(B,G::R)=H_m(B,R)-H_m(B\cup G,R).
$$
Write $H_m(R)=H_m(\varnothing,R)$. The mean, second moment and variance are
$$
 \mu_m=\sum_e l_e H_m(R_e),\quad
 s_m=\sum_{e,f} l_e l_f H_m(R_e\Vert R_f),\quad
 v_m=s_m-\mu_m^2.
$$

**Proof.** The base counts subsets avoiding $B$, with zero numerator if too few marks remain. Among samples avoiding $B$ and meeting $R$, those missing $G$ avoid $B\cup G$. Subtracting the joint probabilities proves the recurrence. Expand $Y$ and $Y^2$ using the indicator product. Ordered pairs include the diagonal. At $m=n$ the unique sample is $P$, so $v_n=0$.

In the rooted case a segment contributes $l_e(1-\binom{n-X_e}{m}/\binom{n}{m})$ with $X_e=|D_e|$. Ignore absent segments and subtract only positive miss terms from the observed length $Y(P)$. This gives [3, Eq. 5 and Table 1],
$$
 \mu_m=Y(P)-\sum_{1\leq X_e\leq n-m} l_e
 \frac{\binom{n-X_e}{m}}{\binom{n}{m}}.
$$

**Theorem 2.** Let $x_i$ be the observed category counts and $f_j$ the number of categories of abundance $j$. Set $a=(n-1)f_1$ and $d=2f_2$. The axis
$$
 c_m=1-\sum_i\frac{x_i}{n}
 \frac{\binom{n-x_i}{m}}{\binom{n-1}{m}}\quad (0\leq m<n),\qquad
 c_n=1-\frac{f_1}{n}r,\quad
 r=\begin{cases} a/(a+d)&a+d>0,\\1&a+d=0\end{cases}
$$
is nondecreasing from zero. We use [2, Eqs. 4a and 4b] with the displayed endpoint convention. Table 1 of [3] gives this reference formula for $f_2>0$ and refers elsewhere for $f_2=0$. In the latter case our convention uses $1-f_1/n$, including zero for a lone observation.

**Proof.** Hold out a uniformly chosen mark and sample $m$ of the others. Conditional on the held category, the binomial ratio is the miss probability. Summing by held marks gives the formula. Each ratio is nonincreasing because, while positive, its successive factor is $(n-x_i-m)/(n-1-m)$ for $m+1<n$. At $m=n-1$ only singletons can be missed. Therefore $c_{n-1}=1-f_1/n\leq c_n\leq1$.

At an exact match retain every depth with its own moments. For all distinct labels the whole axis is zero even when the lengths differ by depth. For $c_m<q<c_{m+1}$ draw depth $m+1$ with probability $t=(q-c_m)/(c_{m+1}-c_m)$ and depth $m$ otherwise, before sampling the subset. The mean coordinate is $q$ and both raw moments interpolate linearly. Subtracting the squared mixed mean gives
$$
 (1-t)v_m+t v_{m+1}+t(1-t)(\mu_{m+1}-\mu_m)^2.
$$
This design has no solution outside the range of the axis.

## Population averages and the reference point

**Theorem 3.** Suppose the reference positions are independent draws from a finite tip law $p$. Use tip identity as category and let $b_e$ be the total probability distal to $e$. Then
$$
 \mathbb E\,\mu_m^{\rm rooted}=\sum_e l_e[1-(1-b_e)^m]\quad(m\leq n),\qquad
 \mathbb E\, c_m=1-\sum_i p_i(1-p_i)^m\quad(m<n).
$$

**Proof.** Fix the selected indices. For disjoint sets of indices $S,T$ the expectation of a product of factors $f$ on $S$ and $g$ on $T$ is
$(\sum_i p_i f(i))^{|S|}(\sum_i p_i g(i))^{|T|}$ by expanding the finite product measure. Take the indicator of missing a specified cut on $S$. Its probability is $(1-b_e)^m$. For coverage fix a held index outside $S$. The event of label $i$ there and no $i$ on $S$ has probability $p_i(1-p_i)^m$. Sum and average over indices. These identities apply to fixed depths. They do not imply unbiasedness after data-dependent depth selection.

For comparison, let $u$ be the estimated unseen length and $g$ the length of branches with one observed mark in [3, Table 1]. For $k$ extra draws and $d>0$ the displayed extrapolations have the form
$$
 Y(P)+u[1-(1-g/(nu+g))^k],\qquad 1-(f_1/n)r^{k+1}.
$$
Use a constant PD curve when $u=g=0$. At $k=0$ these give the reference pair. For $u,g\geq0$ both increase weakly with nonincreasing increments, since $A-t h^k$ has increment $t h^k(1-h)$ for $t\geq0$ and $0\leq h\leq1$. These are properties of the plug-in formulas. The bootstrap approximation to unconditional uncertainty in [3, pp. 383 and 384] and the statistical accuracy of extrapolation lie outside the conditional calculation.

## Stopping when estimated coverage reaches a target

Draw a uniform random ordering of the fixed marks, revealing one mark at a time. For any nonempty prefix $S$ compute $C(S)$ by the endpoint formula of Theorem 2 with counts and sample size taken from $S$. Stop at the first $S$ with $C(S)\geq q$, or on exhaustion. Record success only if the threshold was reached. The score can decrease. With labels A, A, B, the order A, A, B gives successive values $0,1,5/6$. Target one is reached precisely when both A marks come first, an event of probability $1/3$. With distinct labels no positive target is attainable.

**Theorem 4.** Let $T(S)$ be any decision to stop based on the revealed set. For the crossing problem take $T(S)$ to mean $S\ne\varnothing$ and $C(S)\geq q$. Use a terminal weight $w(S)$ equal to the indicator of success, optionally restricted to a chosen depth. Given a forbidden set $B$, define a recursion on the revealed and remaining sets by
$$
 F_B(S,U)=
 \begin{cases}
 w(S)&T(S)\text{ or }U=\varnothing,\\
 \displaystyle\frac{1}{|U|}\sum_{a\in U\setminus B}
 F_B(S\cup\{a\},U\setminus\{a\})&\text{otherwise}.
 \end{cases}
$$
Use Theorem 1's subtraction with base $H(B,[])=F_B(\varnothing,P)$. Put $Z=H(\varnothing,[])$ and compute $M,Q$ by the sums for $\mu_m,s_m$ using $H(\varnothing,\cdot)$ in place of $H_m$. Then $Z$ is the probability of the chosen event. For $Z>0$ the conditional mean and variance are
$$
 M/Z,\qquad Q/Z-(M/Z)^2.
$$
At $Z=0$ leave the moments undefined. With unrestricted success weight the failure probability is $1-Z$.

**Proof.** Each next mark is uniform among the remaining marks. Multiplying the successive probabilities gives $1/n!$ for any full order. With empty ban and unit weight the recursion returns one by backward induction. Let $X$ be the terminal set. Starting at $(S,U)$ the expected value of $w(X)$ times the indicator that $X$ avoids $B$ is $F_B(S,U)$ times the indicator that $S$ avoids $B$. This holds at a terminal state. Otherwise, any draw in $B$ gives zero and the other draws obey the induction hypothesis. The denominator still includes forbidden marks. Dividing by the allowed set size would change the law.

Apply the same subtraction as in Theorem 1 to these weighted expectations. This gives $H(B,R)$ equal to the expectation of $w(X) I_R(X)$ times the indicator of avoiding $B$. Expand the indicator products to obtain $M=\mathbb E[w(X)Y(X)]$ and $Q=\mathbb E[w(X)Y(X)^2]$. Divide by $Z$ and center. The algebra holds for arbitrary terminal weights with positive total mass. The event interpretation uses indicator weights.

## Grouped evaluation

For a fixed ban give category $i$ capacity $a_i$ equal to its allowed mark count. Omit categories of zero capacity. At depth $m$ record the histogram $h_{a,k}$ of categories of capacity $a$ with $k$ draws. Start with all draws zero. The singleton and doubleton counts are the sums over $a$ at $k=1$ and $k=2$. They determine the stopping test together with $m$. Absorb successful mass at its first crossing. For continuing states with $m<n$, the transition moving one category from $(a,k)$ to $(a,k+1)$ has weight
$$
 \frac{h_{a,k}(a-k)}{n-m}\qquad(k<a).
$$
Indeed, all allowed marks in that group have the same successor histogram, and the numerator counts those marks. The missing transition mass represents forbidden draws. If no allowed marks remain before a crossing, the state contributes zero. Induction over depths proves equivalence with the recursion, even though the histogram forgets which segments were hit. Each ban is applied before grouping.

For maximum category abundance $b$ the possible cells are indexed by $1\leq a\leq b$, $0\leq k\leq a$. Each cell takes values in $\{0,\ldots,n\}$. For fixed $b$ this gives polynomially many histograms. Each pair of segments generates a bounded number of bans by the path criterion. Prefix probabilities at depth $m$ have denominator dividing $n!/(n-m)!$, so their bit lengths are polynomial. The resulting exact algorithm is polynomial for fixed $b$ and rational input lengths and target. Its running time can grow rapidly with $b$.

## References

[1] D. A. Nipperess and F. A. Matsen IV. The mean and variance of phylogenetic diversity under rarefaction. Methods in Ecology and Evolution (2013). [Article](https://doi.org/10.1111/2041-210X.12042)

[2] A. Chao and L. Jost. Coverage-based rarefaction and extrapolation. Ecology (2012). [Article](https://doi.org/10.1890/11-1952.1) and [Appendix B](https://esapubs.org/archive/ecol/E093/238/appendix-B.pdf)

[3] A. Chao, C.-H. Chiu, T. C. Hsieh, T. Davis, D. A. Nipperess and D. P. Faith. Rarefaction and extrapolation of phylogenetic diversity. Methods in Ecology and Evolution (2015). [Article](https://doi.org/10.1111/2041-210X.12247)
