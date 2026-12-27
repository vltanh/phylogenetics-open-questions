# Fixed-parameter Sackin asymptotics

Bauman and Rosenberg grow a rooted binary tree from a unit-mass leaf. They choose a leaf with probability equal to its mass $p$ and replace it by leaves of masses $pX$ and $p(1-X)$. The split fractions at successive vertices are independent with the same fixed law. Their question concerns the mean of the sum of leaf depths for a constant fraction or a symmetric or asymmetric beta law. [Bauman and Rosenberg, Sections 2.1–2.2 and 5](https://doi.org/10.1007/s00285-026-02465-4)

Use the split tree of Broutin and Holmgren with branching factor $2$, bucket parameters $s=s_0=1$ and $s_1=0$, and independent vectors $(X,1-X)$. Each occupied node holds one item. Each new item follows the assigned vectors to its first vacant position, whose selection probability is the product of the daughter fractions on its path. That product is the mass of the corresponding leaf in the speciation process. Exchanging the two daughter subtrees preserves path length, so a uniformly random exchange makes the split vector exchangeable without changing this statistic. [Broutin and Holmgren, Section 2, Eq. (1) and incremental construction](https://doi.org/10.1214/11-AAP812)

An insertion at depth $d$ increases the internal item path length by $d$. In the external completion it replaces the leaf at depth $d$ with two at depth $d+1$, increasing the Sackin index by $d+2$. Starting from the empty split tree and its corresponding single leaf, this gives $S(T_{m+1})=\Psi_m+2m$ after $m$ insertions. The identity uses root depth zero, as in the two sources.

For fixed interior parameters, the size-biased daughter fraction $\Delta$ has conditional probabilities $X$ and $1-X$ of taking the values $X$ and $1-X$, respectively. Broutin and Holmgren's $\mu=\mathbb E[-\log\Delta]$ is therefore $\mathbb E[-X\log X-(1-X)\log(1-X)]>0$. Their Theorem 3.1 gives

$$\mathbb E S(T_{m+1})=\frac{m\log m}{\mu}+m\bigl(2+\varpi(\log m)\bigr)+o(m).$$

The continuous coefficient $\varpi$ is constant when the logarithm of a uniformly chosen component of the split vector is nonlattice. The beta distributions have a density and are nonlattice. A fixed constant $\lambda\in(0,1)$ gives a lattice when $\log \lambda$ and $\log(1-\lambda)$ are integer multiples of a common positive number. In all these cases $\mathbb E S(T_n)\sim n\log n/\mu$. [Broutin and Holmgren, Section 2, Eq. (2), and Theorem 3.1, Eq. (7)](https://doi.org/10.1214/11-AAP812)

For fixed $\lambda$, $\mu$ is its binary entropy. For $X\sim\mathrm{Beta}(a,b)$, differentiation of the beta moments at exponent $1$ gives

$$\mu=\psi(a+b+1)-\frac{a\psi(a+1)+b\psi(b+1)}{a+b},$$

where $\psi$ is the digamma function. Blum–François uses $a=b=\alpha+1$, and Sainudiin–Véber uses $(a,b)=(\alpha+1,\beta+1)$. At the constant endpoints, each split leaves one positive-mass leaf. The tree is a caterpillar with Sackin index $(n^2+n-2)/2$. [Bauman and Rosenberg, Sections 4.1–4.3, Eqs. (10), (12) and (14)](https://doi.org/10.1007/s00285-026-02465-4)
