# Exact calculations

Run `python -B checks/verify.py` from the package root. The [tests](../checks/verify.py) use integers and rational numbers. The [formal results](FORMALIZATION.md) cover the integral recurrence and the certificate criterion, while the numerical evaluations in this report use Python.

## Independent integration on a rooted tree

Let $D=2$, $\mu=1$ and take the clocked tree with a cherry reaching its parent after transformed duration $x$ and an internal edge of transformed duration $y$. The outgroup reaches the root after transformed duration $xy$. For a realized first pair $i,j$ and remaining sample $k$, reroot its genealogy at the first merger. Stationarity, symmetry and the JC69 composition law give the conditional alignment weight

$$
F_{ij}(f,g)=\prod_\ell\frac14\sum_{a\in G}
  T_f(a,o_{i\ell})T_f(a,o_{j\ell})T_g(a,o_{k\ell}),\qquad
T_z(a,b)=\frac{1-z}{4}+z\,\mathbf1_{a=b}.
$$

Here $f$ is the attenuation along each pendant path in the pair and $g$ is the attenuation from their ancestor to the remaining sample. Integrate this product over the transformed waiting times $u,v$ for the first and second mergers. Write $c$ for the specified cherry. The exact result is

$$
\begin{aligned}
D^2 y^D\int_0^1\int_0^1 u^{3D-1}v^{D-1}
  \sum_{i<j} F_{ij}(xyu,xyuv^2)\,dv\,du
+ D^2\int_y^1\int_0^1 u^{D-1}v^{D-1}
  F_c(xu,xy^2v^2/u)\,dv\,du .
\end{aligned}
$$

The first term requires survival of both cherry lineages through the internal edge. Above the root the total rate of the first event is three and each pair has rate one. In the second term the cherry merges on the finite edge. The path to the outsider contains the rest of that edge, with attenuation $y/u$. If $y=1$ the second integral vanishes.

The first integrand after removing the displayed weight is a polynomial of degrees at most $3s,2s$ in $u,v$. The second has the same bounds because the term linear in $g$ alone at a site cancels upon summing over the ancestor. Thus no negative power of $u$ survives. For degree $d$ in one variable, `rule` samples $d+1$ interior rational nodes $t_j$ and solves

$$
\sum_j w_jt_j^r=\frac{1-a^{r+b}}{r+b},\quad 0\le r\le d,
$$

for integration against $t^{b-1}$ on $[a,1]$. The Vandermonde matrix is invertible and the code checks every moment. This calculation uses neither the frequency profiles nor the exponential recursion.

## Hybrid and tree scores

For $(\mathtt{AA},\mathtt{AA},\mathtt{CC})$ and $(\mathtt{CC},\mathtt{AA},\mathtt{AA})$, the clocked hybrid `trio(h,k,y,g)` has endpoint trees with $x=hk$. At $h=k=y=1/2$, exact integration and the polynomial method agree on $U=18809983/66437775360$ and $V=15641279/66437775360$. The shared inheritance optimum is $g=1/2$ with score $3663239053681/54493555491183001600$. The test checks the whole quadratic identity in `paired_fit`.

Allowing each rooted tree to choose its own edge lengths gives a simultaneous upper bound $297151/1494849945600$. The routine `bernstein_upper` computes the Bernstein coefficients and expands the nonnegative slack representation back into monomials. Its exact polynomial check supplies the hypotheses of `upper_certificate`. The clocked hybrid with $h=k=31/32$, $y=1/8$, $g=1/2$ exceeds $5/10^7$. This comparison uses fixed population mutation rates shared by the tree and hybrid families. The hybrid does not have to maximize over durations to give this strict comparison.

## Other checks

At a hybrid reached by different samples, the reference sum conditions on each parental assignment. Two lineages choosing the same parent can coalesce on their shared edge. Sending them on separate copies of that edge would give a different distribution. The test compares the full polynomial, including the quadratic term in inheritance.

Other checks sum observation probabilities at a hybrid with a shared incoming population and at a network with successive hybrids. They test the linked root likelihood, sparse profiles, invalid clocks and parent choices, repeated sampling, zero mutation rate, empty alignments, branch variables, grid bounds and a split limit too small for the requested tolerance.
