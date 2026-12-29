# Exact conditional PD moments on the Chao–Jost coverage axis

Nipperess and Matsen ask whether their fixed-size conditional rarefaction formulas can be extended to coverage standardization. Chao, Chiu, Hsieh, Davis, Nipperess and Faith give coverage-based curves for rooted PD from tip abundance data and estimate unconditional sampling uncertainty by bootstrap. The fixed-reference construction here gives exact conditional moments for both rooting conventions and permits repeated and interior marks. [Nipperess and Matsen, Discussion, p. 571](https://doi.org/10.1111/2041-210X.12042) · [Chao et al., Table 1 and Coverage-based rarefaction and extrapolation](https://doi.org/10.1111/2041-210X.12247)

## Estimated expected coverage

Fix a tree with nonnegative segment lengths and a nonempty reference sample of $n$ marks with category counts $x_i$. Treat different observations as distinct marks even when their positions or category labels coincide. At depth $m$ take a uniformly chosen size-$m$ subset of the marks.

For $m<n$, Chao and Jost's Eq. 4b gives the coordinate

$$
c_m=1-sum_i rac{x_i}{n}rac{inom{n-x_i}{m}}{inom{n-1}{m}}.
$$

Choose a held-out mark uniformly, then draw $m$ marks from the remaining $n-1$. The miss probability conditional on the held-out category $i$ is the displayed binomial ratio, and $x_i/n$ is the chance of holding out that category. Thus $c_m$ is the probability that this draw hits the held-out category. Nested uniform subsamples show that the avoidance probabilities are nonincreasing in $m$. Under multinomial reference sampling, the held-out observation and the sampled positions are independent draws from the population. This gives unbiasedness for the expected population coverage $1-sum_i p_i(1-p_i)^m$ at depths $m<n$.

Use Eq. 4a for the reference endpoint whenever its ratio is defined. Writing $f_1$ and $f_2$ for the singleton and doubleton category counts, the formula is $c_n=1-(f_1/n)(n-1)f_1/((n-1)f_1+2f_2)$. If $f_1=0$, set $c_n=1$. For a reference consisting of a single mark, use the Good–Turing coordinate $1-f_1/n=0$. Since $c_{n-1}=1-f_1/n$ and the factor multiplying $f_1/n$ lies in $[0,1]$, the endpoint preserves monotonicity. At depth $n$, conditional PD equals its observed value with zero conditional variance. [Chao and Jost, Eqs. 2 and 4a–b, Appendix B](https://doi.org/10.1890/11-1952.1)

## Conditional moments

Subdivide the tree at each marked position and at the root if present. For a segment $e$ of length $l_e$, let $R_e$ list the mark subsets that must each be hit to include that segment. The minimal subtree connecting the root to all sampled marks includes $e$ precisely when its distal subset is hit. The minimal unrooted subtree spanning the sampled marks includes $e$ precisely when both complementary subsets separated by $e$ are hit. These rules include the empty sample and the zero unrooted length for a singleton.

For a list $R$ of required subsets, write

$$
H_m(R)=sum_{Jsubseteq operatorname{indices}(R)}
(-1)^{|J|}rac{inom{n-|igcup_{jin J}R_j|}{m}}{inom{n}{m}}.
$$

The numerator counts samples avoiding the union of the sets indexed by $J$, with zero count when fewer than $m$ marks remain. Inclusion–exclusion on the missed required subsets gives the probability that every subset in $R$ is hit. An equivalent recursive evaluation starts with an initially empty ban $B$. For each next required group $A$, subtract the evaluation with ban $Bcup A$ from that with ban $B$ on the remaining groups. At an empty list of required groups return the probability of avoiding $B$. Expanding this recurrence gives the displayed sum, including when the list has repeated sets.

Write $I_e$ for the inclusion indicator of $e$. The probability that both $I_e$ and $I_f$ equal one is $H_m(R_emathbin{+!+}R_f)$, where $+!+$ denotes list concatenation. Expanding the weighted sums and taking expectation gives

$$
mu_m=sum_e l_e H_m(R_e),qquad
s_m=sum_{e,f} l_e l_f H_m(R_emathbin{+!+}R_f),qquad
v_m=s_m-mu_m^2.
$$

The second-moment sum uses ordered pairs, including diagonal terms. Each summand has at most four required sets for an unrooted tree and at most two for a rooted tree. The moments are conditional on the reference marks, their positions and their categories.

## Coverage interpolation

At an exact coordinate $c_m$, keep each matching point labelled with its sample size. Several depths on a plateau can have different conditional PD moments.

Given $c_m<c<c_{m+1}$, draw depth $m+1$ with probability $t=(c-c_m)/(c_{m+1}-c_m)$, and depth $m$ otherwise. Draw the uniform subsample at the selected depth. Its estimated expected-coverage coordinate is $(1-t)c_m+tc_{m+1}=c$. Total expectation gives the mean $(1-t)mu_m+tmu_{m+1}$ and second moment $(1-t)s_m+ts_{m+1}$. The variance is

$$
(1-t)v_m+tv_{m+1}+t(1-t)(mu_{m+1}-mu_m)^2.
$$

The randomized depth is chosen before the subsample. The target refers to the interpolation of the estimated expected-coverage coordinate. Bootstrap variation across reference samples, population coverage confidence intervals, and extrapolation beyond the reference sizes use different sampling models.
