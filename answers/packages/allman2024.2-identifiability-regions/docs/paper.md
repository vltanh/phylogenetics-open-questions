# Where the hybrid node of a 3-cycle is identifiable from quartet concordance factors

## 1. The question

Under the network multispecies coalescent, the quartet concordance factors (CFs) of a binary
level-1 network can detect a 3-cycle, but whether they locate its hybrid node depends on the
numerical parameters. Allman, Baños, Garrote-López and Rhodes (2024, Theorems 10, 11 and 19) show that the
parameters at which the hybrid node is identifiable and those at which it is not both have positive
measure, and ask where the boundaries between the two regimes lie (§6, p. 33: "as the numerical
parameters vary, the semidirected topology may pass between identifiable and non-identifiable
regimes, and the boundaries of these are not known").

This note describes these regions. For each placement of the hybrid node we give the image of its
parameterization exactly, by a one-variable existential test with polynomial inequalities, and prove
that the boundary of that image lies on an explicit finite list of algebraic hypersurfaces: the
images of the faces of the parameter box where two parameters reach their bounds, together with one
fold, where the coalescence factor of the hybrid block has a local maximum along the fibre. So the
boundary of the region where the hybrid node is identifiable lies on explicit algebraic
hypersurfaces in parameter space, identifiability is constant on each cell of their complement, and
it is decided exactly at any rational point. The exact test of membership in an image is
equivalent to the one of the catalogue answer
`answers/packages/allman2024.1-stochastic-triangle-coordinates`, which uses another chart of the
same fibre; the boundary theorems, the regions and the cases with single-taxon blocks are new. When a block is a single taxon the images have closed forms: for
blocks of sizes $(1,n_1,n_2)$ each image is cut out by a few explicit polynomial inequalities in the
three coordinates, and each piece of its boundary is the image of a face of the parameter box; for
blocks of sizes $(1,1,n-2)$ the hybrid node is identifiable exactly when it is above the large block
and the concordance factor of the split $bb'|S_1S_2$, for a pair $b,b'$ of that block that
straddles its top node, is at most $1/3$. The
published sign conditions are necessary but not sufficient: at an exact rational point the hybrid
node is identifiable while every published condition leaves a second placement open.

## 2. Setting

### 2.1 The local parameterization

A 3-cycle splits the taxa into three blocks, the taxa below each of its nodes. We use the seven
local parameters of Allman, Baños, Garrote-López and Rhodes (2024, Appendix B), in edge-probability
form ($e^{-t}$ for an edge of
length $t$). With the hybrid node above block $X$, the hybrid edge of inheritance $\gamma$ coming
from the node above $Y$ and the one of inheritance $1-\gamma$ from the node above $Z$:

- $\gamma\in(0,1)$; $x\in(0,1)$, the tree edge of the cycle, between the nodes above $Y$ and $Z$;
- $h_1,h_2\in(0,1]$, the hybrid edges of $\gamma$ and $1-\gamma$ (length $0$ allowed, infinite
  length not);
- $p_X,p_Y,p_Z\in(0,1)$: for a chosen pair of taxa of a block $B$, the probability that their two
  lineages are still apart at the node of the cycle above $B$ (the edge probability of the edge
  from the cycle to $B$, for a pair of a tree block that straddles the block's top node; see
  *Networks* below).

Write $\Theta=(0,1)^2\times(0,1]^2\times(0,1)^3$ for the parameter box and, with
$c=\gamma(1-\gamma)$, $u=\gamma^2h_1$, $v=(1-\gamma)^2h_2$,

$$K=u+v+c(3-x),\quad L_Y=\gamma+(1-\gamma)x,\quad L_Z=1-\gamma+\gamma x,$$
$$M_{XY}=u+xv+2c,\qquad M_{XZ}=xu+v+2c.$$

For blocks of two taxa or more, the coordinates are three times the minor CFs of the quartets with
a pair from one block and one taxon from each of the others ($s$), and with pairs from two blocks
($m$). Placement $X$ gives

$$\Phi_X(\theta)=(s_X,s_Y,s_Z,m_{XY},m_{XZ},m_{YZ})=(p_XK,\;p_YL_Y,\;p_ZL_Z,\;p_Xp_YM_{XY},\;p_Xp_ZM_{XZ},\;p_Yp_Zx).$$

These are the coordinates $(b,c,d,a,e,f)$ of the catalogue answer
`answers/packages/allman2024.1-stochastic-triangle-coordinates`. The quartets with three or four
taxa in one block do not involve the placement: the lineages of a block that leave its top node are
exchangeable, so these concordance factors are fixed by the subnetwork below the block's top node. Placements $Y$ and $Z$ are the
same map with the block labels permuted; exchanging the two non-hybrid blocks together with
$\gamma\leftrightarrow1-\gamma$, $h_1\leftrightarrow h_2$ leaves the image unchanged, so the image
$I_Y$ of placement $Y$ is the image $I_X$ with the labels $X$ and $Y$ exchanged.

**Definition.** The hybrid node is *identifiable* at $\theta\in\Theta$ of placement $X$ if
$\Phi_X(\theta)\notin I_Y\cup I_Z$. Write $\Omega_X\subseteq\Theta$ for the set of such $\theta$.

**Networks.** Allman, Baños, Garrote-López and Rhodes (2024, Proposition 12 and Fig. 8) show that the
CFs of a network with a 3-cycle factor through the parameters of the subnetworks below the cycle and
this local map. Root the semidirected network on the tree edge of the 3-cycle: this is a valid
rooting unless a subnetwork forces the root into itself, and the CFs do not depend on the rooting.
The three subnetworks then hang below the cycle. For a pair $b,b'$ of a block $B$, let
$\sigma_B(b,b')$ be the probability that their lineages do not coalesce below the block's top node;
the coordinates of the pair are those above with $p_B=\ell_B\,\sigma_B(b,b')$, where $\ell_B$ is the
edge probability of the edge from the cycle to the block. The quartets with three or four taxa in
one block do not involve the placement: the lineages that leave the block's top node are
exchangeable, so these CFs are fixed by the subnetwork below it. Hence a network that differs only
in the placement of the hybrid node and keeps the parameters of the subnetworks has the same CFs
exactly when its local coordinates agree; and when the parameters of each subnetwork are
determined by the CFs of the quartets within its block, every network with the same CFs keeps them.
All placements then scale the coordinates of block $B$ by the same known factor $\sigma_B$, so the
comparison is that of this note for the coordinates divided by these factors, with $p_B=\ell_B$:
in the parameters $(\gamma,x,h_1,h_2,\ell_X,\ell_Y,\ell_Z)$ the identifiability regions are those
described here, and the thresholds stated in the coordinates hold for the rescaled coordinates.
When the blocks are trees, a pair that straddles a block's top node has $\sigma_B=1$, so no
rescaling is needed, and the internal edges of a tree are identified by its quartets. For
subnetworks with cycles of their own, $\sigma_B<1$ for every pair, and the parameters are
identified generically except near 3-cycles (Allman et al. 2024, Theorem 30). We do not treat
subnetworks that force the root, which exclude some placements and change the factor of their
block, or whose parameters their own quartets do not determine.

This is the comparison of Theorem 10 of Allman et al. (the 6-taxon network with three cherries);
their Theorem 11, on 5-taxon networks with a single-taxon block, is the setting of Section 5.

### 2.2 Ratios

The ratios

$$\alpha=\rho_{XY}=\frac{m_{XY}}{s_Xs_Y}=\frac{M_{XY}}{KL_Y},\qquad
\beta=\rho_{XZ}=\frac{m_{XZ}}{s_Xs_Z}=\frac{M_{XZ}}{KL_Z},\qquad
\tau=\rho_{YZ}=\frac{m_{YZ}}{s_Ys_Z}=\frac{x}{L_YL_Z}$$

do not depend on $p_X,p_Y,p_Z$. The coordinates $(\alpha,\beta,\tau,s_X,s_Y,s_Z)$ are a bijection
of the open orthant onto itself, and we use them throughout. Three identities, checked in
`checks/verify_triangle.py`, place the published conditions:

$$1-\tau=\frac{\gamma(1-\gamma)(1-x)^2}{L_YL_Z},\qquad
K\big((\alpha-1)L_Y+(\beta-1)L_Z\big)=\gamma(1-\gamma)(1-x)^2,$$
$$\alpha+\beta-2\tau=\frac{\gamma(1-\gamma)(1-x)^2(\gamma h_1+(1-\gamma)h_2+2)}{KL_YL_Z}.$$

So $\tau<1$ (Proposition 8 of Allman et al. on the 5-taxon subsets), $\alpha+\beta>2\tau$ (their
Proposition 9, the test $G$), and $\max(\alpha,\beta)>1$. The last condition is not among the
published ones and is stronger than them: $\alpha=\beta=0.9$, $\tau=0.8$ passes $G$, $\tau<1$ and
$\alpha,\beta>\tfrac23$ (Eq. (4) in the proof of their Theorem 11) but fails it.

## 3. The chart of the fibre

Let $\phi=1-2\tau P+\tau P^2$ and define, for $P\in(0,1)$, the polynomials in $P$, each linear in
$(\alpha,\beta)$:

$$\begin{aligned}
\mathrm{Den}&=(\beta-1)(1-P)+P(\alpha-1)(1-\tau P),\\
n_1&=2-4\tau P+2\tau^2P^2-\alpha P(1-\tau P)^2+\beta\big(\tau P^3-4\tau P^2+3\tau P+2P-2\big),\\
n_2&=2-2\tau P-\alpha P(2-3\tau P+\tau P^2)-\beta(1-P),\\
H_1&=2-P-\tau P+\alpha P(\tau P-1)-\beta(1-P)(2-P),\\
H_2&=1+P-\tau P-\tau P^2+\alpha P(2\tau P-P-1)-\beta(1-P),\\
K_c&=P(1-P)(1-\tau)-s_X\,\mathrm{Den},
\end{aligned}$$

and $P_Z=(1-s_Z)/(1-\tau s_Z)$.

**Lemma 3.1 (chart).** A point $d$ of the open orthant with coordinates $(\alpha,\beta,\tau,s_X,s_Y,s_Z)$
lies in $I_X$ if and only if $0<\tau<1$, $s_Z<1$, and some $P\in(s_Y,P_Z)$ has

$$\mathrm{Den}>0,\quad n_1>0,\quad n_2>0,\quad H_1\le0,\quad H_2\le0,\quad K_c>0.\tag{F}$$

The parameters over $d$ are in bijection with these $P$, through $P=L_Y$ and

$$x=\frac{\tau P(1-P)}{1-\tau P},\quad \gamma=\frac{P(1-\tau)}{\phi},\quad
h_1=\frac{(1-P)\,n_1}{P(1-\tau)\,\mathrm{Den}},\quad h_2=\frac{P(1-\tau)\,n_2}{(1-P)(1-\tau P)\,\mathrm{Den}},$$
$$K=\frac{P(1-P)(1-\tau)}{\mathrm{Den}},\quad L_Z=\frac{1-P}{1-\tau P},\quad
p_X=\frac{s_X}{K},\quad p_Y=\frac{s_Y}{P},\quad p_Z=\frac{s_Z}{L_Z}.$$

*Proof.* The map $(\gamma,x)\mapsto(P,\tau)=(L_Y,\,x/(L_YL_Z))$ sends $(0,1)^2$ into $(0,1)^2$
($\tau<1$ by the first identity of §2.2), and the formulas for $x$ and $\gamma$ invert it: they
satisfy $L_Y=P$ and $x/(L_YL_Z)=\tau$, and they land in $(0,1)$ because
$1-\tau P-\tau P(1-P)=1-\tau P(2-P)>0$ and $\phi-P(1-\tau)=(1-P)(1-\tau P)>0$. For fixed
$(\gamma,x)$, $K$, $M_{XY}$ and $M_{XZ}$ are affine in $(u,v)$, and solving
$M_{XY}=\alpha KP$, $M_{XZ}=\beta KL_Z$ for $(u,v)$ gives the stated $h_1,h_2$ and $K$. Since
$(1-P)n_1-P(1-\tau)\mathrm{Den}=\phi H_1$ and $P(1-\tau)n_2-(1-P)(1-\tau P)\mathrm{Den}=\phi H_2$ with
$\phi=(1-P)^2+(1-\tau)P(2-P)>0$, the conditions $h_1,h_2\in(0,1]$, $K>0$ are
$\mathrm{Den}>0$, $n_1,n_2>0$, $H_1,H_2\le0$. Finally $p_X<1$, $p_Y<1$, $p_Z<1$ are $K_c>0$,
$P>s_Y$ and $P<P_Z$. All identities are checked exactly in `checks/verify_triangle.py`. $\square$

The test is decided exactly at any rational $d$ by real-root isolation of the six polynomials on
$(s_Y,P_Z)$ (`checks/triangle.py`). It agrees with the exact solver of the catalogue answer
`allman2024.1`, which uses another chart of the same fibre, on every random rational point tried
(`checks/crosscheck_allman2024_1.py`).

**Lemma 3.2 (quadrilaterals).** Fix $(\tau,P)\in(0,1)^2$. The map $(h_1,h_2)\mapsto(\alpha,\beta)$
is a projective transformation whose denominator $K$ is positive on $[0,1]^2$; it maps $[0,1]^2$
homeomorphically onto a convex quadrilateral $\overline Q_P$ with vertices $v_{ij}$, the images of
$(h_1,h_2)=(i,j)$. Its edges $h_1=0$, $h_1=1$, $h_2=0$, $h_2=1$ lie on the lines $n_1=0$, $H_1=0$,
$n_2=0$, $H_2=0$, and $\mathrm{Den}>0$ on $\overline Q_P$.

*Proof.* $\alpha=M_{XY}/(KP)$ and $\beta=M_{XZ}/(KL_Z)$ with $K,M_{XY},M_{XZ}$ affine in
$(u,v)=(\gamma^2h_1,(1-\gamma)^2h_2)$, and $K\ge c(3-x)>0$. The Jacobian determinant is
$-\gamma^3(1-\gamma)^3(1-x)^3/(L_YL_ZK^3)\ne0$, and the inverse is the rational map of Lemma 3.1.
$\square$

## 4. Results for blocks of two taxa or more

**Theorem 1 (the boundary of an image).** Let $d$ be a boundary point of $I_X$ in the open orthant.
Then $\tau=1$, or $0<\tau<1$ and $d$ lies on one of the following hypersurfaces:

1. the corner surfaces $\Sigma_{00},\Sigma_{01},\Sigma_{10},\Sigma_{11}$ (images of
   $(h_1,h_2)=(i,j)$), of degrees 5, 6, 6, 3 in $(\alpha,\beta,\tau)$:
   $$\begin{aligned}
   \Sigma_{00}:\;&3\alpha^3\beta-2\alpha^3-16\alpha^2\beta^2\tau+6\alpha^2\beta^2+12\alpha^2\beta\tau-6\alpha^2\beta+3\alpha\beta^3+12\alpha\beta^2\tau-6\alpha\beta^2-4\alpha\beta\tau^2-2\beta^3=0,\\
   \Sigma_{11}:\;&\alpha^2+9\alpha\beta\tau-7\alpha\beta-7\alpha\tau+3\alpha+\beta^2-7\beta\tau+3\beta+\tau^2+3\tau=0,
   \end{aligned}$$
   and $\Sigma_{01}$, $\Sigma_{10}$ (mirror images under $\alpha\leftrightarrow\beta$), given in
   `checks/verify_triangle.py`;
2. the vertices where the stem bound of the hybrid block meets an edge:
   $\operatorname{res}_P(K_c,e)=0$ for $e\in\{n_1,n_2,H_1,H_2\}$ (images of $p_X=1$ with $h_1$ or $h_2$
   at a bound);
3. the **fold** $\operatorname{disc}_P(K_c)=0$:
   $$\big((1-\tau)-s_X(\alpha-\beta)\big)^2-4s_X(\beta-1)\big((1-\tau)-s_X\tau(\alpha-1)\big)=0,$$
   where $K$, along the fibre, has a local maximum equal to $s_X$ (images of $p_X=1$ at a stationary
   point of $K$);
4. the ends of the interval of $P$: $e(s_Y)=0$ and the numerator of $e(P_Z)$, for
   $e\in\{n_1,n_2,H_1,H_2,K_c\}$ (images of $p_Y=1$ or $p_Z=1$ with one more parameter at a bound),
   and $1-s_Y-s_Z+\tau s_Ys_Z=0$, where the interval is empty (images of $p_Y=p_Z=1$).

The resultants also have factors such as $\alpha-1$ and $\beta-1$ that do not vanish on the images
of the faces; keeping them only enlarges the list. The fold is a genuine fold: where its point lies
inside the edge $K_c=0$ of the quadrilateral cut by the stem bound, $K_c$ has a strict local maximum
in $P$, so no nearby $P$ covers it. Every kind of hypersurface in the list carries boundary points:
random sampling finds all of them except two kinds, and exact witnesses show these two and the fold
(`checks/witnesses.py`).

In words: within $0<\tau<1$, the boundary of the image of a placement is contained in the images of
the faces of the parameter box on which two of $h_1>0$, $h_1\le1$, $h_2>0$, $h_2\le1$, $p_X<1$,
$p_Y<1$, $p_Z<1$ become equalities, and of the fold of the face $p_X=1$. No other critical set of
the parameterization reaches the boundary.

**Theorem 2 (the ratio test).** The set $R$ of ratio triples $(\alpha,\beta,\tau)$ of $I_X$ is
$\{0<\tau<1,\ \exists P\in(0,1)\text{ with }\mathrm{Den},n_1,n_2>0,\ H_1,H_2\le0\}$. It is open,
and its boundary within $0<\tau<1$ lies on $\alpha=1$, $\beta=1$, $\Sigma_{00}$, $\Sigma_{01}$ and
$\Sigma_{10}$. No boundary point of $R$ is the image of the corner $(h_1,h_2)=(1,1)$: the curve that
this corner traces lies in the interior of $R$. (The zero set $\Sigma_{11}$ is larger than that curve
and does meet the boundary, where it crosses $\Sigma_{00}$.)

The ratios alone exclude a placement whenever its relabelled ratio triple is outside $R$. For
uniform parameters this gives the same answer as the full test in about 98% of draws; the rest
need the stem bounds of Theorem 1 (`checks/montecarlo_seed11.txt`, numerical).

**Corollary 3 (the identifiability regions).** Let $Z_Y$ and $Z_Z$ be the unions of the hypersurfaces
of Theorem 1, with the plane $\tau=1$, for placements $Y$ and $Z$ (the labels relabelled), and let
$Z^\ast_X=\Phi_X^{-1}(Z_Y\cup Z_Z)\subset\Theta$. Then $Z^\ast_X$ is the zero set in $\Theta$ of
finitely many explicit nonzero polynomials in $(\gamma,x,h_1,h_2,p_X,p_Y,p_Z)$, the boundary of
$\Omega_X$ in $\Theta$ lies in $Z^\ast_X$, and on each connected component of
$\Theta\setminus Z^\ast_X$ the hybrid node is either identifiable at every point or at none. At a
rational parameter point, identifiability is decided exactly by Lemma 3.1.

**Example 4 (the published conditions are not sufficient).** At the rational point
$(\gamma,x,h_1,h_2,p_X,p_Y,p_Z)=(\tfrac12,\tfrac7{10},\tfrac9{10},\tfrac15,\tfrac35,\tfrac3{10},\tfrac3{10})$
the coordinates are $(s_X,s_Y,s_Z,m_{XY},m_{XZ},m_{YZ})=(\tfrac{51}{100},\tfrac{51}{200},\tfrac{51}{200},\tfrac{171}{1250},\tfrac{2547}{20000},\tfrac{63}{1000})$,
with $\rho_{XY}=\tfrac{304}{289}$, $\rho_{XZ}=\tfrac{283}{289}$, $\rho_{YZ}=\tfrac{280}{289}$. The
exact test gives $I_X$ only, so the hybrid node is identifiable. The published conditions for a
hybrid above $Y$ all hold: $\rho_{XY}+\rho_{YZ}>2\rho_{XZ}$ (Proposition 9 of Allman et al.),
$\rho_{XZ}<1$ (their Proposition 8), $\rho_{YX},\rho_{YZ}>\tfrac23$ (Eq. (4) in the proof of their
Theorem 11), and $s_X,s_Z<1$ (`checks/example4.py`). For uniform parameters the hybrid node is identifiable at about 59% of parameter
points, and the published conditions certify about 43% of all points, that is about 72% of the
identifiable ones. Adding $\max(\rho_{W1},\rho_{W2})>1$ for each other placement $W$ certifies no
further point in these samples, while the ratio test of Theorem 2 alone certifies about 97% of the
identifiable points (Monte Carlo with 20,000 draws and two seeds, `checks/montecarlo_seed11.txt` and
`checks/montecarlo_seed99.txt`).

## 5. Blocks with a single taxon

When a block is a single taxon, the coordinates that involve that block's pairs do not exist,
and the comparison is between images in a space of lower dimension. We write $\Theta_0=(0,1)^2\times(0,1]^2$
for the cycle parameters $(\gamma,x,h_1,h_2)$; the formulas for $K$, $L_Y$, $L_Z$, $M_{XY}$, $M_{XZ}$ are those of
Section 2.1. For blocks of sizes $(1,n_1,n_2)$, with $S$ the single taxon and $n_1,n_2\ge2$, the coordinates
that involve the cycle are $d=(m,s_A,s_B)$ with $m=m_{AB}$, and $\rho=m/(s_As_B)$; the three placements are
$S$, $A$ and $B$, with images $I_S,I_A,I_B\subset(0,\infty)^3$. For blocks of sizes $(1,1,n-2)$ the only such
coordinate is $s_B$. The quartets with three or four taxa in one block do not depend on the placement.
The statements below are in the coordinates of pairs that straddle their block's top node, which
is the observed data when the blocks are trees; for blocks with cycles they apply to the
coordinates divided by the factors $\sigma_B$ of Section 2.1, and the regions in the parameters are
unchanged.

**Relation to published results.** Parts of these results are known. On $I_S$, $\rho<1$ is
Proposition 8 of Allman et al. (in these coordinates their $f_{abc}=(s_As_B-m)/3$, positive on
the network $N_{5\text{-}3_1}$), and on $I_A$, $\rho>\tfrac23$ is their $\tilde f<0$ on
$N_{5\text{-}3_2}$ (proof of their Theorem 11; $\tilde f=(2s_As_B-3m)/6$). In the case $(1,1,n-2)$,
the range $(0,\tfrac54)$ of $K$ is Proposition 7 of Baños (2019), and $s_B>1$ suffices for the
hybrid above the large block by Proposition 6 of Allman et al. What is new is the exact images, the
criteria in both directions and the boundary cases. The published certificates cover part of the
regions: for uniform parameters, $\rho\le\tfrac23$ certifies about 91% of the points where the
hybrid above the single taxon is identifiable, and the anomaly $s_A>1$ about 9% of those where the
hybrid above a large block is (`checks/single/xcheck_mc.txt`). For blocks of sizes $(2,2,1)$ the
theorems below settle the comparison among the 5-taxon networks of Theorem 11 of Allman et al.; the
tree gives $\rho=1$ and adds nothing.

### 5.1 The case $(1,n_1,n_2)$

The blocks are a singleton $S$ and blocks $A$, $B$ with two taxa or more. The data are
$d = (m, s_A, s_B) \in  (0,\infty )^3$ with $m = m_{AB}$, and $\rho  = m/(s_A s_B)$. The three placements are
$S$ (hybrid above $S$), $A$ and $B$.

#### The hybrid above the singleton

**Theorem 5 (proved; `checks/single/check_S_image.py`).**

$$I_S=\{(m,s_A,s_B):\ m>0,\ 0<s_A<1,\ 0<s_As_B-m<(1-s_A)(1-s_B)\}.$$

On $I_S$, $s_B < 1$ and $0 < \rho  < 1$. For fixed $\rho  \in  (0,1)$ the slice is
$\{(s_A, s_B) \in  (0,1)^2 : 1 - s_A - s_B + \rho  s_A s_B > 0\}$, which is symmetric in $A$ and $B$.

*Proof.* Take $Y = A$, $Z = B$ (the other assignment is the image of this one under
$\gamma  \leftrightarrow  1-\gamma$). Then $s_A = p_A L_Y$, $s_B = p_B L_Z$, $m = p_A p_B x$.

Forward. $m > 0$ and $s_A < 1$ are clear. The identity $L_Y L_Z - x = \gamma (1-\gamma )(1-x)^2$ gives
$s_A s_B - m = p_A p_B \gamma (1-\gamma )(1-x)^2 > 0$. Next, $(1-s_A)(1-s_B) - (s_A s_B - m) = F$ with
$F = 1 - s_A - s_B + m$. As a function of $(p_A, p_B)$, $F$ is bilinear, with values
$1, 1-L_Y, 1-L_Z, 0$ at the corners $(0,0), (1,0), (0,1), (1,1)$. It therefore equals
$(1-p_A)(1-p_B) + p_A(1-p_B)(1-L_Y) + (1-p_A)p_B(1-L_Z)$. Here $1-L_Y = (1-\gamma )(1-x) > 0$ and
$1-L_Z = \gamma (1-x) > 0$, so $F > 0$ on the open square.

Converse. Let $d$ satisfy the inequalities. Then $\rho  \in  (0,1)$. Moreover
$(1-s_A)(1-s_B) = F + (s_A s_B - m) > 0$ and $s_A < 1$, so $s_B < 1$. The map
$(\gamma , x) \mapsto  (P, Q) = (L_Y, L_Z)$ is a bijection from $(0,1)^2$ onto
$T = \{(P,Q) \in  (0,1)^2 : P + Q > 1\}$, with inverse $x = P + Q - 1$, $\gamma  = (1-Q)/(2-P-Q)$. The data
are produced exactly when $x = \rho PQ$, $P > s_A$ and $Q > s_B$ (then $p_A = s_A/P$,
$p_B = s_B/Q$ and $p_A p_B x = \rho  s_A s_B = m$). On $T$, $x = \rho PQ$ is the curve
$Q(P) = (1-P)/(1-\rho P)$, $0 < P < 1$, which lies in $T$ because $1 - Q = (1-\rho )P/(1-\rho P) > 0$. It is
strictly decreasing, since $dQ/dP = (\rho -1)/(1-\rho P)^2$. So a point with $P > s_A$ and $Q > s_B$
exists iff $Q(s_A) > s_B$. Finally, $Q(s_A) - s_B = F/(1 - \rho  s_A)$, which is positive. $\square$

The hypotheses cannot be dropped. $(m, s_A, s_B) = (1.42, 1.2, 1.2)$ satisfies
$0 < s_A s_B - m < (1-s_A)(1-s_B)$ and has $s_A > 1$. The point $(0, 0.3, 0.3)$ fails only $m > 0$.

#### The hybrid above a block with two taxa or more

Take the hybrid above $A$. By the symmetry $\gamma  \leftrightarrow  1-\gamma$, $h_1 \leftrightarrow  h_2$, which maps
$(K, L_Y, M_{XY})$ to $(K, L_Z, M_{XZ})$ (checked in `checks/single/check_A_reduction.py`), we may put $B$ at the
$\gamma$-node. Write $L = L_Y$ and $M = M_{XY}$. Then

$$s_A=p_AK,\qquad s_B=p_BL,\qquad m=p_Ap_BM,\qquad \rho=\frac{M}{KL}.$$

**Definition.** For $\rho , t > 0$ let
$K^*(\rho , t) = \sup \{ K(\theta ) : \theta  \in  \Theta_0 , M(\theta ) = \rho  K(\theta ) L(\theta ), L(\theta ) > t \}$, with $\sup \emptyset  = -\infty$.

**Lemma 5.1 (proved).** $I_A = \{ d \in  (0,\infty )^3 : s_A < K^*(\rho , s_B) \}$.

*Proof.* If $\theta$ has $M = \rho KL$, $K > s_A$ and $L > s_B$, then $p_A = s_A/K$ and $p_B = s_B/L$
lie in $(0,1)$ and reproduce $d$. Conversely, parameters producing $d$ have $\rho  = M/(KL)$,
$K = s_A/p_A > s_A$ and $L = s_B/p_B > s_B$. Finally, some $\theta$ in the set defining
$K^*(\rho , s_B)$ has $K(\theta ) > s_A$ iff $s_A < K^*(\rho , s_B)$, by the definition of a supremum. $\square$

So the inequality on $s_A$ is always strict, whether or not the supremum is attained.

**Constants.** For $\rho  > 0$ and $t > 0$ set

$$\begin{aligned}
L_0&=\frac{2-\rho}{2\rho}, & \kappa&=\frac{3\rho-2}{\rho^2},\\
L_c&=\frac{\rho+1-\sqrt{(5\rho-1)(\rho-1)}}{2\rho}, & c_3&=\frac{3\rho-1+\sqrt{(5\rho-1)(\rho-1)}}{2\rho^2},\\
L_-&=\frac{1+3\rho-\sqrt{(9\rho-1)(\rho-1)}}{4\rho}, & L_U&=\frac{3-\sqrt{9-8/\rho}}{2},\\
K_U(\rho,t)&=\frac{(1-t)(2-3\rho t+\rho t^2)}{(1-\rho t)^2}, & \gamma_U(\rho,t)&=\frac{2-3\rho t+\rho t^2}{1-\rho t}.
\end{aligned}$$

The square roots are real for $\rho  \ge  1$. $L_c$ is the smaller root of
$f(L) = \rho L^2 - (\rho +1)L + 2 - \rho$, $L_-$ the smaller root of $g(L) = 2\rho L^2 - (1+3\rho )L + 2$, and $L_U$ the
smaller root of $n_U(L) = 2 - 3\rho L + \rho L^2$. Also $c_3 = (2 - L_c)/\rho  = 1 + L_c - L_c^2$ is the larger
root of $\rho ^2s^2 - (3\rho -1)s + 1$. At $\rho  = 1$ all of $L_c, L_-, L_U, c_3$ equal 1.

**Theorem 6 (the frontier; proved; `checks/single/check_A_reduction.py`, `checks/single/check_A_frontier.py`).**

(a) If $\rho  \le  2/3$, then $K^*(\rho , t) = -\infty$ for every $t$.

(b) If $2/3 < \rho  \le  1$, then for $0 < t < 1$

$$K^*(\rho,t)=\min\Big\{\kappa(\rho),\ \frac{1-t}{1-\rho t}\Big\},$$

for $\rho<1$ the first term being the smaller iff $t \le  L_0$ (at $\rho=1$ both equal $1$), and $K^*(\rho , t) = -\infty$ for $t \ge  1$.

(c) If $\rho  > 1$, then for $0 < t < L_U(\rho )$

$$K^*(\rho,t)=\min\Big\{c_3(\rho),\ \frac{2-t}{\rho},\ K_U(\rho,t)\Big\},$$

and $K^*(\rho , t) = -\infty$ for $t \ge  L_U(\rho )$. For $1 < \rho  < 2$, $0 < L_0 < L_c < L_- < L_U < 1/\rho$, and the
minimum is $c_3$ on $(0, L_c]$, $(2-t)/\rho$ on $[L_c, L_-]$ and $K_U$ on $[L_-, L_U)$. For $\rho  \ge  2$,
$L_c \le  0 < L_- < L_U < 1/\rho$, the term $c_3$ is never the minimum, and the minimum is $(2-t)/\rho$ on
$(0, L_-]$ and $K_U$ on $[L_-, L_U)$. In particular $K^*(\rho , 0+) = 2/\rho$ for $\rho  \ge  2$.

(d) The supremum is attained iff $\rho  = 1$ (where $K^* = 1$). The image condition $s_A < K^*$ is
strict in every case.

(e) The fibre over $s_B$ is nonempty iff $s_B < 1$ and $2/3 < \rho  < 2/(s_B(3 - s_B))$.

By the formulas, $K^*(\rho , \cdot )$ is continuous and nonincreasing where it is finite, and (b) and (c)
agree at $\rho  = 1$. The largest value of $K^*$ is $5/4 = c_3(6/5)$, taken for $\rho  = 6/5$, $t \le  1/2$
(then $L_c = 1/2$; $c_3 = 1 + L_c - L_c^2 \le  5/4$). In the scripts $L_U$ is written `LU0` and $L_-$
is written `Lm`. The supremum is approached on the
following faces of the closed parameter box ($p_A \to  1$ throughout):

| piece | where | value | limit parameters of the hybrid above $A$ |
|---|---|---|---|
| I | $2/3 < \rho  \le  1$, $t \le  L_0$ | $\kappa (\rho )$ | $\gamma  \to  L_0$, $x \to  0$, $h_1 \to  0$, $h_2 = 1$; $p_B = s_B/L_0$ |
| II | $2/3 < \rho  \le  1$, $L_0 \le  t < 1$ | $(1-t)/(1-\rho t)$ | $h_2 = 1$, $L \to  t$ (so $p_B \to  1$), $\gamma$ in an interval |
| III | $1 < \rho  < 2$, $t \le  L_c$ | $c_3(\rho )$ | $\gamma  \to  L_c$, $x \to  0$, $h_1 = h_2 = 1$; $p_B = s_B/L_c$ |
| IV | $\rho  > 1$, $\max(L_c,0) \le  t \le  L_-$ | $(2-t)/\rho$ | $\gamma  \to  t$, $x \to  0$, $h_1 = 1$, $h_2 = ((2-t)/\rho  - t(3-2t))/(1-t)^2$, $p_B \to  1$ |
| V | $\rho  > 1$, $L_- \le  t < L_U$ | $K_U(\rho ,t)$ | $\gamma  \to  \gamma _U(\rho ,t)$, $L \to  t$, $h_1 = 1$, $h_2 \to  0$, $p_B \to  1$ |

In branch lengths, $x \to  0$ or $h \to  0$ is an infinitely long edge, $h = 1$ an edge of length 0,
and $p \to  1$ a stem of length 0. Piece II coincides with the boundary $1 - s_A - s_B + m = 0$ of
$I_S$.

`checks/single/constants_table.txt` lists the switch points for sample values of $\rho$; for example at $\rho  = 1.3$,
$L_c = 0.3906$, $c_3 = 1.2380$, $L_- = 0.5978$, $L_U = 0.6565$.

**Proof of Theorem 6.**

**Lemma 5.2 (slopes).** $M - K = -(1-x)(v + c)$ and $M - xK = (1-x)(u + c(2-x))$. Hence
$x < M/K < 1$, also when $u = 0$ or $v = 0$. So on the constraint set, $x < \rho L < 1$.

**Lemma 5.3 (pushing to the far edges).** Fix $(\gamma , x)$ and put $r = \rho L$, with $x < r < 1$. The
function $G = M - rK = (1-r)u + (x-r)v + c(2 - r(3-x))$ is constant along the direction
$d = (r-x, 1-r)$ in the $(u,v)$-plane, and $K$ grows along $d$ at rate $1-x > 0$. Both entries
of $d$ are positive.

Take $\theta  = (\gamma , x, u, v)$ with $G = 0$. Move from $(u,v)$ along $d$ until $u = \gamma ^2$ or
$v = (1-\gamma )^2$ is reached. The path stays in $\mathcal Q(\gamma ) = (0, \gamma ^2] \times  (0, (1-\gamma )^2]$, keeps $\gamma$, $x$ (hence
$L$) and $G = 0$, and does not decrease $K$. The line $\{G = 0\}$ meets $u = \gamma ^2$ with $K = K_1$ and
$v = (1-\gamma )^2$ with $K = K_2$. The path stops at the first of the two, so its endpoint has
$K = \min(K_1, K_2) \ge  K(\theta )$. Hence

$$K^*(\rho,t)=\sup\{\min(K_1,K_2)(\gamma,x):\ L(\gamma,x)>t,\ \{G=0\}\cap\mathcal Q(\gamma)\ne\emptyset\}.$$

**Lemma 5.4 (the two crossings).** $K_2 = (1-\gamma )(1-x)/(1-r)$ and
$K_1 = \gamma (1-x)(2-L)/(r-x)$. In the chart $(\gamma , L)$ with $x = (L-\gamma )/(1-\gamma )$, a bijection from
$(0,1)^2$ onto $\{0 < \gamma  < L < 1\}$:

$$K_2=\frac{1-L}{1-\rho L},\qquad K_1=\frac{\gamma(1-L)(2-L)}{D_1},\qquad D_1=\gamma(1-\rho L)-(1-\rho)L=(1-\gamma)(\rho L-x).$$

**Lemma 5.5 (when the line meets the rectangle).** For $x < r < 1$, $\{G = 0\}$ meets $\mathcal Q(\gamma )$ iff
$G(V_{01}) < 0 < G(V_{10})$, where $V_{10} = (\gamma ^2, 0)$ and $V_{01} = (0, (1-\gamma )^2)$.

*Proof.* $G$ is strictly increasing in $u$ and strictly decreasing in $v$. On $\mathcal Q(\gamma )$ its infimum
is $G(V_{01})$ and its supremum $G(V_{10})$, neither attained, because $V_{01}$ has $u = 0$ and $V_{10}$ has
$v = 0$. Since $\mathcal Q(\gamma )$ is connected, $0$ is a value of $G$ iff $\inf < 0 < sup$. $\square$

In the chart, $G(V_{10}) = \gamma (1-\rho L)(\gamma _U - \gamma )$ and $G(V_{01}) = -q$ with
$q(\gamma , L) = (1-\rho L)\gamma (\gamma  - 1 + L) - (1-\rho )L$. Also $q = K(V_{01})(\rho L - \sigma_{01})$, where
$\sigma_{01} = M(V_{01})/K(V_{01}) > x$ by Lemma 5.2, so $q > 0$ already forces $\rho L > x$. With Lemmas 5.2 to
5.5,

$$K^*(\rho,t)=\sup\{\min(K_1,K_2)(\gamma,L):\ (\gamma,L)\in E(\rho),\ L>t\},\tag{$\star$}$$
$$E(\rho)=\{0<\gamma<L<1:\ \rho L<1,\ \gamma<\gamma_U(\rho,L),\ q(\gamma,L)>0\}.$$

**Lemma 5.6 (which edge, monotonicity).** On $E(\rho )$, where $D_1 > 0$ and $1-\rho L > 0$:

$$K_1-K_2=\frac{(1-L)\big(\gamma(1-L)(1-\rho L)-(\rho-1)L\big)}{(1-\rho L)D_1},\qquad
\frac{\partial K_1}{\partial\gamma}=\frac{(\rho-1)L(1-L)(2-L)}{D_1^2},\qquad \frac{dK_2}{dL}=\frac{\rho-1}{(1-\rho L)^2}.$$

*Case $\rho  \le  1$.* Here $(\rho -1)L \le  0$, so $K_1 \ge  K_2$ on $E(\rho )$ by Lemma 5.6, and the objective in
(★) is $K_2(L)$. As a function of
$\gamma$, $q$ is a quadratic with leading coefficient $1-\rho L > 0$ and $q(0, L) = -(1-\rho )L \le  0$. So
$\{\gamma  > 0 : q > 0\}$ is a half-line $(\gamma _q, \infty )$, and some $\gamma  \in  (0, L)$ has $q > 0$ iff $q(L, L) > 0$.
The identity $q(L, L) = 2\rho L(1-L)(L - L_0)$ shows that this happens iff $L > L_0$. If $\rho  \le  2/3$,
then $L_0 \ge  1$ and $E(\rho ) = \emptyset$; this is (a). If $2/3 < \rho  \le  1$, then $\gamma _U - L = g(L)/(1-\rho L)$. The
discriminant of $g$ is $(9\rho -1)(\rho -1) < 0$ for $1/9 < \rho  < 1$, and $g = 2(1-L)^2$ at $\rho  = 1$. So
$\gamma _U > L$ on $(0,1)$, the condition $\gamma  < \gamma _U$ is implied by $\gamma  < L$, and the $L$-projection of
$E(\rho )$ is $(L_0, 1)$. Hence $K^*(\rho , t) = \sup \{ K_2(L) : \max(t, L_0) < L < 1 \}$. For $\rho  < 1$, $K_2$ is
strictly decreasing, so $K^* = K_2(\max(t, L_0)) = \min(K_2(t), K_2(L_0))$ and it is not attained.
Finally $K_2(L_0) = \kappa (\rho )$. For $\rho  = 1$, $K_2 ≡ 1$, attained. This proves (b) and the case $\rho  \le  1$ of
(d).

*Case $\rho  > 1$.* Now $E(\rho ) \subset  \{L < 1/\rho \}$, and $D_1 = \gamma (1-\rho L) + (\rho -1)L > 0$ for every $\gamma  > 0$, so
$K_1(\cdot , L)$ is strictly increasing on $\gamma  > 0$.

Step 1 (the roots). $g(0) = 2$, $g(1/\rho ) = (1-\rho )/\rho  < 0$, and $g$ is convex. So $g$ has exactly
one root $L_-$ in $(0, 1/\rho )$, with $g > 0$ before it and $g < 0$ after it. Thus $\gamma _U \ge  L$ iff
$L \le  L_-$. Next, $n_U(1/\rho ) = (1-\rho )/\rho  < 0$, the other root of $n_U$ is at least $3/2$, and
$n_U = g + L(1-\rho L)$. Hence $L_- < L_U < 1/\rho$, and $\gamma _U > 0$ iff $L < L_U$. For $L \ge  L_U$ the
$\gamma$-slice of $E(\rho )$ is empty. $g(2/(3\rho )) = 2/(9\rho ) > 0$ gives $\rho L_- > 2/3$. For $f$: $f(0) = 2-\rho$,
$f(1/\rho ) = 1-\rho  < 0$, $f$ convex. For $1 < \rho  < 2$, $f$ has exactly one root $L_c$ in $(0, 1/\rho )$.
Since $f(L_0) = (2-\rho )/4 > 0$ and $L_0 < 1/\rho$, $L_0 < L_c$. Since $g = 2f + (\rho -1)(2-L)$,
$g(L_c) = (\rho -1)(2-L_c) > 0$, so $L_c < L_-$. For $\rho  \ge  2$, $f < 0$ on $(0, 1/\rho )$.

Step 2 (an upper bound on each slice). Let $\mu (L) = \min(L, \gamma _U(L))$ for $0 < L < L_U$. If
$(\gamma , L) \in  E(\rho )$, then $\gamma  < \mu (L)$, so $K_1(\gamma , L) < K_1(\mu (L), L)$ and

$$\min(K_1,K_2)(\gamma,L)\le\bar\Phi(L):=\min\big(K_1(\mu(L),L),\ K_2(L)\big),$$

with strict inequality when $\bar\Phi (L) = K_1(\mu (L), L)$.

Step 3 (the bound is approached). If $q(\mu (L), L) > 0$, then every $\gamma  < \mu (L)$ close to $\mu (L)$
gives a point of $E(\rho )$, and the objective tends to $\bar\Phi (L)$ as $\gamma  \uparrow  \mu (L)$. This holds in two
cases. For $L \in  [L_-, L_U)$, $\mu  = \gamma _U$ and $\rho L = \sigma_{10}(\gamma _U, L)$ (the slope of $V_{10}$), while
$\sigma_{10} - \sigma_{01} = (1-L)(1 + (1-\gamma )(1-\gamma -L))/((3-\gamma -L)(1+\gamma -\gamma ^2-\gamma L)) > 0$; so
$q = K(V_{01})(\sigma_{10} - \sigma_{01}) > 0$. For $L \in  (0, L_-]$, $\mu  = L$ and $q(L, L) > 0$ iff $L > L_0$. So the
supremum $\Phi (L)$ of the objective over the slice equals $\bar\Phi (L)$ for $\max(L_0, 0) < L < L_U$, and
$\Phi  \le  \bar\Phi$ everywhere.

Step 4 (the shape of $\bar\Phi$). On $(0, L_-]$, $K_1(L, L) = (2-L)/\rho$, so
$\bar\Phi  = \min((2-L)/\rho , K_2(L))$, and $(2-L)/\rho  - K_2 = f(L)/(\rho (1-\rho L))$. For $1 < \rho  < 2$, $\bar\Phi  = K_2$
(strictly increasing) on $(0, L_c]$ and $\bar\Phi  = (2-L)/\rho$ (strictly decreasing) on $[L_c, L_-]$. For
$\rho  \ge  2$, $\bar\Phi  = (2-L)/\rho$ on $(0, L_-]$.

On $[L_-, L_U)$, $K_1(\gamma _U, L) = K_U(\rho , L)$ and
$K_2 - K_U = (1-L)(\rho L(2-L) - 1)/(1-\rho L)^2$ with $2(\rho L(2-L) - 1) = (\rho -1)L - g(L) > 0$. So
$\bar\Phi  = K_U$. Moreover $dK_U/dL = h/(1-\rho L)^3$ with $\rho h = (y-1)^3 - (\rho -1)^2(3y-1)$, $y = \rho L$. On this
interval $2/3 < y < 1$, so $h < 0$, and $K_U$ is strictly decreasing, from
$K_U(L_-) = (2-L_-)/\rho$ (because $\gamma _U(L_-) = L_-$) to $K_U(L_U) = 0$.

So $\bar\Phi$ is continuous on $(0, L_U)$. It rises to its maximum $\bar\Phi (L_c) = c_3$ and then strictly
decreases ($1 < \rho  < 2$), or strictly decreases throughout ($\rho  \ge  2$).

Step 5 (conclusion). If $t < L_c$, then $K^* \ge  \Phi (L_c) = \bar\Phi (L_c) = c_3$, because
$L_0 < L_c < L_U$; and $K^* \le  \max \bar\Phi  = c_3$. If $t \ge  \max(L_c, 0)$, every $L > t$ exceeds $L_0$, so
$K^* = \sup \{ \bar\Phi (L) : t < L < L_U \} = \bar\Phi (t)$ for $t < L_U$, and $K^* = -\infty$ for $t \ge  L_U$.

The three-term minimum in (c) agrees with this. $K_U(t) = K_1(\gamma _U(t), t)$ and
$(2-t)/\rho  = K_1(t, t)$, and $K_1$ increases in $\gamma$, so $K_U \ge  (2-t)/\rho$ iff $t \le  L_-$. Also
$(2-t)/\rho  \ge  c_3$ iff $t \le  L_c$. For $\rho  \ge  2$, $c_3 \ge  2/\rho$, because
$(5\rho -1)(\rho -1) - (\rho +1)^2 = 4\rho (\rho -2)$.

For $\rho  > 1$ the supremum is never attained. If $t < L_c$, a feasible point with $L \ne  L_c$ has
value at most $\bar\Phi (L) < c_3$, and one with $L = L_c$ has value $< c_3$ because
$\bar\Phi (L_c) = K_1(L_c, L_c)$ and Step 2 is strict there. If $t \ge  \max(L_c, 0)$, a feasible point with
$L > t$ has value at most $\bar\Phi (L) < \bar\Phi (t)$. This completes (c) and (d). For (e), the
fibre is nonempty iff $s_B < 1$ (when $\rho  \le  1$) or $s_B < L_U(\rho )$ (when $\rho  > 1$). Since the
other root of $n_U$ exceeds 1, $s_B < L_U$ iff $s_B < 1$ and $n_U(s_B) = 2 - \rho  s_B(3-s_B) > 0$. $\square$

#### Polynomial form of $I_A$ and the faces

Write

$$\begin{aligned}
P_{I}&=m^2-3ms_B+2s_As_B^2, & P_{II}&=1-s_A-s_B+m,\\
P_{III}&=m^2-3ms_B+(1+s_A)s_B^2, & P_{IIIa}&=2m^2-3ms_B+s_As_B^2,\\
P_{IV}&=m-s_B(2-s_B), & P_{V}&=(s_A-m)^2-(1-s_B)\big(2s_A-(3-s_B)m\big),
\end{aligned}$$

and $P'$ for $P$ with $s_A$ and $s_B$ exchanged.

**Theorem 7 (proved; `checks/single/check_A_frontier.py`; also checked numerically, `checks/single/xcheck_mc.txt` (d)).**

$$\begin{aligned}
I_A\cap\{m<s_As_B\}&=I_S\cap\{P_{I}<0\}=\{0<m<s_As_B,\ s_A<1,\ P_{II}>0,\ P_{I}<0\},\\
I_A\cap\{m\ge s_As_B\}&=\{m\ge s_As_B>0,\ s_B<1,\ P_{IV}<0,\ P_{V}<0,\ (P_{IIIa}<0\text{ or }P_{III}<0)\}.
\end{aligned}$$

*Proof.* The identities

$$\begin{aligned}
s_A\rho^2-3\rho+2&=P_{I}/(s_As_B^2), & s_A(1-\rho s_B)-(1-s_B)&=-P_{II},\\
\rho^2s_A^2-(3\rho-1)s_A+1&=P_{III}/s_B^2, & 2\rho^2s_A-(3\rho-1)&=P_{IIIa}/(s_As_B^2),\\
\rho s_A-(2-s_B)&=P_{IV}/s_B, & s_A(1-\rho s_B)^2-(1-s_B)\,n_U(s_B)&=P_{V}/s_A,
\end{aligned}$$

with $m = \rho  s_A s_B$, turn each comparison of $s_A$ with a term of Theorem 6 into the sign of
one polynomial.

For $\rho  < 1$: $s_A < \kappa$ iff $P_{I} < 0$, which also forces $\rho  > 2/3$. $s_A < (1-s_B)/(1-\rho s_B)$
iff $P_{II} > 0$ when $s_B < 1$. And $(1-t)/(1-\rho t) < 1$.

For $\rho  \ge  1$: $s_A < (2-s_B)/\rho$ iff $P_{IV} < 0$. $[s_B < L_U\text{ and }s_A < K_U(s_B)]$ iff
$[s_B < 1\text{ and }P_{V} < 0]$, because $P_{V} < 0$ with $s_B < 1$ forces $n_U(s_B) > 0$, and the other
root of $n_U$ exceeds 1. Finally $s_A < c_3$ iff $2\rho ^2s_A - (3\rho -1) < \sqrt{(5\rho -1)(\rho -1)}$, iff
$P_{IIIa} < 0$ or $P_{III} < 0$, by $(2\rho ^2s - (3\rho -1))^2 - (5\rho -1)(\rho -1) = 4\rho ^2(\rho ^2s^2 - (3\rho -1)s + 1)$.
At $\rho  = 1$ the system reads $s_A < 1$, $s_B < 1$, as it should. $\square$

**Proposition 5.7 (the boundary pieces are images of faces; proved; `checks/single/check_A_frontier.py`).**
The data map of the hybrid above $A$ sends

- $\{x = 0, h_1 = 0, h_2 = 1, p_A = 1\}$ into $\Sigma_{I} = \{P_{I} = 0\}$;
- $\{h_2 = 1, p_A = p_B = 1\}$ into $\Sigma_{II} = \{P_{II} = 0\}$;
- $\{x = 0, h_1 = h_2 = 1, p_A = 1\}$ into $\Sigma_{III} = \{P_{III} = 0\}$;
- $\{x = 0, h_1 = 1, p_A = p_B = 1\}$ into $\Sigma_{IV} = \{P_{IV} = 0\}$;
- $\{h_1 = 1, h_2 = 0, p_A = p_B = 1\}$ into $\Sigma_{V} = \{P_{V} = 0\}$.

By the proof of Theorem 6, the part of $\partial I_A$ on each $\Sigma$ is approached along that face.

#### Identifiability

**Theorem 8 (hybrid above the singleton; proved; `checks/single/check_identifiability.py`).** Let
$d \in  I_S$, so $\rho  < 1$. Then $I_A \cap  \{\rho  < 1\} = I_S \cap  \{s_A < \kappa (\rho )\}$ and
$I_B \cap  \{\rho  < 1\} = I_S \cap  \{s_B < \kappa (\rho )\}$, and

$$S\text{ is identifiable at }d\iff\min(s_A,s_B)\ge\kappa(\rho)=\frac{3\rho-2}{\rho^2}\iff P_{I}\ge0\text{ and }P_{I}'\ge0.$$

The boundary inside $I_S$ is $\Sigma_{I} \cup  \Sigma_{I}'$, and it belongs to the identifiable side. At fixed
$\rho$:

- for $\rho  \le  2/3$, that is $3m\le 2s_As_B$, every point of $I_S$ is identifiable;
- for $2/3 < \rho  < 2\sqrt2 - 2 \approx  0.8284$, the identifiable slice is the curvilinear triangle
  $\{(s_A,s_B)\in(0,1)^2 : s_A \ge  \kappa , s_B \ge  \kappa , 1 - s_A - s_B + \rho s_As_B > 0\}$, with corner $(\kappa , \kappa )$, sides on $s_A = \kappa$
  and $s_B = \kappa$ (each running from $\kappa$ to $L_0$), and the open edge $P_{II} = 0$;
- for $\rho  \ge  2\sqrt2 - 2$ nothing is identifiable.

In the parameters of the hybrid above $S$ (with $A$ at the $\gamma$-node), $S$ is identifiable iff

$$x^2\min\Big(\frac{p_A}{L_Z},\frac{p_B}{L_Y}\Big)\ge x-2\gamma(1-\gamma)(1-x)^2,$$

and always when $x \le  2\gamma (1-\gamma )(1-x)^2$, which is $\rho  \le  2/3$. In the parameters of the confusable
placement above $A$, $\Sigma_{I}$ is the image of the face
$\{\gamma  = L_0(\rho ), x = 0, h_1 = 0, h_2 = 1, p_A = 1\}$. In branch lengths, this is the cycle's tree edge and
the $\gamma$ hybrid edge infinitely long, and the other hybrid edge and the stem of $A$ of length 0.
$\Sigma_{I}'$ is the image of the same face of the placement above $B$.

*Proof.* By Theorem 5, $I_{S,\rho}  = \{s_A, s_B < 1, s_A < K_2(s_B)\}$ with $K_2(t) = (1-t)/(1-\rho t)$.
By Theorem 6(b), $I_{A,\rho}  = \{s_B < 1, s_A < \min(\kappa , K_2(s_B))\}$ (empty for $\rho  \le  2/3$). Since
$1 - K_2(t) = (1-\rho )t/(1-\rho t) > 0$, this is $I_{S,\rho}  \cap  \{s_A < \kappa \}$. The statement for $B$ follows by
symmetry, as $P_{II}$ is symmetric. So $d \notin  I_A \cup  I_B$ iff $s_A \ge  \kappa$ and $s_B \ge  \kappa$, which in
data are $P_{I} \ge  0$ and $P_{I}' \ge  0$.

$K_2$ is a decreasing involution with $K_2(\kappa ) = L_0$, and
$L_0 - \kappa  = (4 - 4\rho  - \rho ^2)/(2\rho ^2)$. For $\kappa  > 0$, the slice $\{s_A, s_B \ge  \kappa \} \cap  I_{S,\rho}$ is nonempty iff
$\kappa  < K_2(\kappa ) = L_0$, iff $\rho  < 2\sqrt2 - 2$.

The parameter forms come from $P_{I} = p_A p_B^2 (p_A x^2 - L_Z(x - 2c(1-x)^2))$, its mirror
$P_{I}' = p_A^2 p_B (p_B x^2 - L_Y(x - 2c(1-x)^2))$, and $\rho  = x/(x + c(1-x)^2)$. $\square$

**Theorem 9 (hybrid above a large block; proved; `checks/single/check_identifiability.py`,
`checks/single/check_A_frontier.py`).** Let $d \in  I_A$. Then

$$A\text{ is identifiable at }d\iff m>s_As_B\ \text{ and }\ \big(s_A\ge1\ \text{ or }\ P_{V}'\ge0\big),$$

where $P_{V}' = (s_B - m)^2 - (1 - s_A)(2s_B - (3 - s_A)m)$. In the parameters of the hybrid above
$A$, this reads

$$M>KL\ \text{ and }\ \Big(p_AK\ge1\ \text{ or }\ p_B(L-p_AM)^2\ge(1-p_AK)\big(2L-(3-p_AK)p_AM\big)\Big).$$

Inside $I_A$, the boundary of the identifiable set is the surface $\Sigma_{V}' = \{P_{V}' = 0\}$, which
belongs to the identifiable side. In the parameters of the confusable placement above $B$ (with
$A$ at its $\gamma$-node), $\Sigma_{V}'$ is the image of the face $\{h_1 = 1, h_2 = 0, p_A = p_B = 1\}$: the
hybrid edge toward $A$ of length 0, the one toward $S$ infinitely long, and both stems of length 0.

At fixed $\rho  > 1$ the picture is as follows. Write $k(t) = K^*(\rho , t)$ for $t < L_U$ and $k = 0$
beyond, and let $s^*(\rho )$ be the unique root in $(L_-, L_U)$ of

$$C(s)=\rho(\rho+1)s^3-6\rho s^2+3(\rho+1)s-2,$$

the fixed point of $K_U(\rho , \cdot )$. The identifiable slice is

$$\mathcal R_{A,\rho}=\{s_A<k(s_B),\ s_B\ge k(s_A)\}
=\{s_A>s^*,\ s_B<L_U,\ s_A<k(s_B),\ (s_A\ge L_U\text{ or }s_B\ge K_U(\rho,s_A))\}.$$

It is bounded by the graph $s_A = k(s_B)$ for $s_B < s^*$ (excluded; pieces III, IV and part of V, or IV and part of V when $\rho\ge2$), by the axis $s_B=0$ (excluded),
and by the mirror graph $s_B = K_U(\rho , s_A)$ for $s^* < s_A < L_U$ (included). The two meet at
$(s^*, s^*)$ on the diagonal, a point outside $I_A$. `checks/single/constants_table.txt` gives $s^*$; for example
$s^*(1.3) = 0.6319$.

*Proof.* If $\rho  < 1$, $d \in  I_S$ by Theorem 8. If $\rho  = 1$, $I_{A,1} = I_{B,1} = (0,1)^2$ by
Theorem 6(b). So let $\rho  > 1$; then $d \notin  I_S$.

For $d \in  I_A$, $s_B < L_U < 1/\rho$. By Theorem 6(c) applied to $B$, $d \in  I_B$ iff
$s_A < L_U$ and $s_B < \min(c_3, (2-s_A)/\rho , K_U(\rho , s_A))$. The first two terms of the minimum
exceed $s_B$. Indeed $(2-s_A)/\rho  > 1/\rho$ when $s_A < 1$, and $c_3 \ge  (2 - L_-)/\rho  > 1/\rho$, using
$L_c < L_-$ for $\rho  < 2$ and $c_3 \ge  2/\rho$ for $\rho  \ge  2$. So $d \in  I_B$ iff $s_A < L_U$ and
$s_B < K_U(\rho , s_A)$, iff $s_A < 1$ and $P_{V}' < 0$, by the argument for $P_{V}$ in Theorem 7 with
$A$ and $B$ exchanged. The parameter form uses
$P_{V}' = p_B [p_B (L - p_A M)^2 - (1 - p_A K)(2L - (3 - p_A K) p_A M)]$ and
$m - s_A s_B = p_A p_B (M - KL)$.

For the fixed-$\rho$ picture, $K_U(s) - s = -C(s)/(1-\rho s)^2$. $K_U - id$ is strictly decreasing on
$[L_-, L_U)$, from $(2-L_-)/\rho  - L_- > 0$ to $-L_U$, so $s^*$ exists and is unique. Points of the
mirror graph are $(t, w)$ with $w = K_U(t)$, $t \in  (L_-, L_U)$. Such a point lies in $I_A$ iff
$w < L_U$ and $t < k(w)$.

- If $w \le  L_-$, then $k(w) \ge  (2-L_-)/\rho  > L_U > t$, so the point lies in $I_A$.
- If $w \in  (L_-, L_U)$, then $k(w) = K_U(w)$. A point with $t = K_U(w)$ would lie on both graphs,
  so $P_{V}(t, w, m) = P_{V}(w, t, m) = 0$ with $m = \rho tw$. The identity
  $P_{V}(a,b,m) - P_{V}(b,a,m) = (a-b)(1-m)(a+b-2)$ then forces $t = w = s^*$, since
  $m < w < 1$ and $t + w < 2$. So $K_U(K_U(t)) - t$ vanishes on this range only at $s^*$.

Let $t_1 < t_2$ be the points of $(L_-, L_U)$ with $K_U(t_1) = L_U$ and $K_U(t_2) = L_-$; the range
above is $t \in  (t_1, t_2)$. As $t \downarrow  t_1$, $K_U(K_U(t)) \to  K_U(L_U) = 0 < t_1$; as $t \uparrow  t_2$,
$K_U(K_U(t)) \to  K_U(L_-) = (2-L_-)/\rho  > t_2$. So $K_U(K_U(t)) - t$ is negative on $(t_1, s^*)$ and
positive on $(s^*, t_2)$. Hence the mirror graph meets $I_A$ exactly for $t \in  (s^*, L_U)$: for
$t \le  t_1$ its $s_B$ is at least $L_U$, and at $t = s^*$ the point is $(s^*, s^*)$ with
$k(s^*) = s^*$.

Finally, $\mathcal R_{A,\rho}  \cap  \{s_A \le  s^*\} = \emptyset$. Take $s_A \le  s^*$ with $s_B \ge  k(s_A)$. If $s_A \le  L_-$, then
$s_B \ge  (2-L_-)/\rho  > L_U$ and $d \notin  I_A$. Otherwise $s_B \ge  K_U(s_A) \ge  s^*$. If $s_B \ge  L_U$, then
$d \notin  I_A$ again. If not, $k(s_B) = K_U(s_B) \le  K_U(K_U(s_A)) \le  s_A$, because $s_A \in  (t_1, s^*]$,
and again $d \notin  I_A$. $\square$

So identifiability of the hybrid block $A$ needs $\rho  > 1$ and an $s_A$ beyond the diagonal fixed
point $s^*(\rho )$. When $s_A \ge  L_U(\rho )$, no hybrid above $B$ can produce the data at all, because its
$L$ would have to exceed $s_A$; the anomaly $s_A \ge  1$ is one instance. The published test
$m > s_A s_B$ ($\rho  > 1$) excludes $S$, and the condition $s_A \ge  1$ or $P_{V}' \ge  0$ is exactly what
excludes $B$.

#### Numerical cross-checks

The following agree with Theorems 6 to 9 (numerical; `checks/single/xcheck_frontier.txt` and
`checks/single/xcheck_mc.txt`).

- The exact $K^*$ against a multistart optimizer (SLSQP, 60 starts) on a grid of 180 points
  $(\rho,t)$ with $\rho$ from $0.68$ to $5$: on the 132 points with a nonempty fibre the two differ
  by at most $4\cdot10^{-7}$, and on the other 48 both find the fibre empty. Dense sampling of the
  constraint set never exceeds $K^*$ by more than $4\cdot10^{-11}$, two million random parameters
  satisfy $K(\theta)\le K^*(\rho(\theta),L(\theta))$, and at 1,495 random $(\rho,t)$ explicit parameters on the
  faces of Theorem 6 come within $10^{-6}$ of $K^*$.
- For 1,500 uniform parameters of the hybrid above $A$, the exact images put 1,409 in $I_B$ and 527
  in $I_S$, and the hybrid is identifiable for 82; an optimizer-based test of $I_B$ agrees on every
  draw, and every draw placed in $I_B$ or $I_S$ is reproduced by explicit parameters of that
  placement.
- With $10^6$ uniform draws each, the hybrid above a large block is identifiable for 5.91% of
  parameters and the hybrid above the single taxon for 21.66%; the criteria of Theorems 8 and 9 and
  the image tests agree on every draw, and Theorems 6 and 7 agree on $10^6$ random data points.

### 5.2 The case $(1,1,n-2)$

The blocks are singletons $S_1$, $S_2$ and a block $B$ with two taxa or more. The only coordinate
that involves the cycle is $s_B$, taken from a pair of $B$ with $S_1$ and $S_2$.

**Theorem 10 (proved; `checks/single/check_11n.py`).** Over $\Theta_0$, $K$ takes exactly the values in $(0, 5/4)$.
Hence

$$I_B=(0,\tfrac54),\qquad I_{S_1}=I_{S_2}=(0,1).$$

The placements above $S_1$ or $S_2$ are never identifiable. The placement above $B$ is identifiable
iff $s_B \ge  1$ (non-strict), that is iff $p_B (\gamma ^2h_1 + (1-\gamma )^2h_2 + \gamma (1-\gamma )(3-x)) \ge  1$, that is iff
the concordance factor of the displayed split $bb'|S_1S_2$ is at most $1/3$. The value $s_B = 1$ is
attained with $p_B < 1$: for example $\gamma  = 1/2$, $x = 1/5$, $h_1 = h_2 = 1$ give $K = 6/5$, and
$p_B = 5/6$.
For uniform parameters of the hybrid above the large block, it is identifiable at about 0.53% of
parameter points (`checks/single/xcheck_11n.txt`).

*Proof.* $1 + c - K = \gamma ^2(1-h_1) + (1-\gamma )^2(1-h_2) + cx > 0$ and $5/4 - (1 + c) = (\gamma  - 1/2)^2 \ge  0$, so
$K < 5/4$. $K - 2c = \gamma ^2h_1 + (1-\gamma )^2h_2 + c(1-x) > 0$, so $K > 0$. $K$ is continuous on the
connected set $\Theta_0$, with $K(1/2, x, 1, 1) = 5/4 - x/4 \to  5/4$ and
$K(ε, 1/2, 1, ε) \to  0$, so $K(\Theta_0 ) = (0, 5/4)$. Then $\{p_B K\} = (0, 5/4)$: for $s \in  (0, 5/4)$, take
$K \in  (s, 5/4)$ and $p_B = s/K$. For the hybrid above $S_1$, $s_B = p_B L_Y$ or $p_B L_Z$
depending on the side of $B$. $1 - L_Y = (1-\gamma )(1-x)$ and $1 - L_Z = \gamma (1-x)$ are positive, and
$L_Y \to  \gamma$ as $x \to  0$, so $L_Y$ and $L_Z$ take every value in $(0,1)$ and $I_{S_1} = (0,1)$. The
same holds for $S_2$. $\square$

## 6. Proofs

### 6.1 Edges

**Lemma 6.1.** Let $(\tau,P_0)\in(0,1)^2$ and let $(\alpha,\beta)$ lie in the relative interior of
an edge of $\overline Q_{P_0}$. Then $(\alpha,\beta)$ lies in the image of the open square
$(0,1)^2$ in $\overline Q_P$ for some $P$ arbitrarily close to $P_0$.

*Proof.* Let $f\in\{n_1,n_2,-H_1,-H_2\}$ be the constraint of the edge, written so that the open
square is $f>0$ near the edge. The other constraints are strict at $(P_0;\alpha,\beta)$, so they stay
strict for $P$ near $P_0$; it suffices that $f(P;\alpha,\beta)>0$ for some $P$ near $P_0$. Since
$f(P_0)=0$, this holds unless $\partial_Pf(P_0)=0$, that is, unless $(\alpha,\beta)$ is the envelope
point of the family of lines $f(P;\cdot)=0$ at $P_0$. The linear system $f=\partial_Pf=0$ in
$(\alpha,\beta)$ has a unique solution except where its determinant vanishes, and there it has none:
for $n_1$ the determinant is $-2(\tau P-1)D_1$ with the minor $2(\tau P-1)^4\neq0$; for $n_2$ it is
$2D_3$ with $D_3=-(1-\tau)-\tau(1-P)^3<0$; for $H_1$ and $H_2$ the Gröbner basis of the determinant
and both minors contains $(\tau-1)^2$. At the envelope point,

$$\begin{aligned}
\partial_P^2n_1\cdot\mathrm{Den}&=\frac{6P^2\tau(1-\tau)^3(1-\tau P)\phi^2}{D_1^2},&
\partial_P^2n_2\cdot\mathrm{Den}&=\frac{6\tau(1-P)^2(1-\tau)\phi^2}{D_3^2},\\
\partial_P^2H_1\cdot(-H_2)&=-\frac{4P^2(1-P)^2(1-\tau)^4}{D_2^2},&
\partial_P^2H_2\cdot(-H_1)&=-\frac{4P^2(1-P)^2(1-\tau)^4}{D_4^2},
\end{aligned}$$

with $D_1,\dots,D_4$ the polynomials of `checks/verify_triangle.py`. On the relative interior of the
edges $h_1=0$ and $h_2=0$ we have $\mathrm{Den}>0$; on that of $h_1=1$ we have $h_2<1$, so $-H_2>0$;
on that of $h_2=1$, $-H_1>0$. So $\partial_P^2n_1>0$, $\partial_P^2n_2>0$, $\partial_P^2H_1<0$ and
$\partial_P^2H_2<0$ there: in each case $\partial_P^2f>0$, so $f$ has a strict local minimum $0$ at
$P_0$ and is positive at nearby $P\ne P_0$. $\square$

**Lemma 6.2 (the fold).** At the envelope point of the lines $K_c(P;\cdot)=0$,
$\partial_P^2K_c=-2(1-\tau)^2/\phi<0$. Hence $K_c$ has a strict local maximum $0$ there, and the
point is not in $\{K_c>0\}$ for any $P$ near $P_0$. $\square$

**Lemma 6.3 (the ends of $(0,1)$).** $\mathrm{Den}(0)=\beta-1$, $n_1(0)=2(1-\beta)$,
$\mathrm{Den}(1)=(1-\tau)(\alpha-1)$ and $n_2(1)=2(1-\tau)(1-\alpha)$. So a limit of points of
$\overline Q_{P_k}$ with $P_k\to0$ has $\beta=1$, and with $P_k\to1$ has $\alpha=1$. $\square$

**Lemma 6.4 (the corner $(1,1)$ is covered).** For every $(\tau,P_0)\in(0,1)^2$ the vertex
$v_{11}(P_0)$ lies in the image of the open square in $\overline Q_P$ for some $P\in(0,1)$.

*Proof.* With $D_v=(1-\tau)(1+P_0-P_0^2)+\tau(1-P_0)^2>0$,

$$H_1(P;v_{11}(P_0))=-\frac{(P-P_0)(1-\tau)^2\big(P(1+P_0)-2P_0\big)}{D_v},\qquad
H_2(P;v_{11}(P_0))=\frac{(P-P_0)(1-\tau)^2\big(P(P_0-2)+P_0\big)}{D_v},$$

so both are negative exactly when $P>r_1=2P_0/(1+P_0)$ or $P<r_2=P_0/(2-P_0)$. Let
$G=(1-\tau)(2-P_0)(1+P_0)+2\tau(1-P_0)^2>0$. At $P=r_1$: $\mathrm{Den}\,D_v=P_0(1-P_0)(1-\tau)G/(1+P_0)^2>0$,
$n_1D_v=2P_0^2(1-\tau)^2G/(1+P_0)^2>0$ and $n_2D_v=-(1-P_0)^2C_1/(1+P_0)^3$. At $P=r_2$:
$\mathrm{Den}>0$ likewise, $n_2D_v=2(1-P_0)^2(2-P_0-P_0\tau)G/(2-P_0)^3>0$ and
$n_1D_v=P_0^2(1-\tau)^2C_2/(2-P_0)^3$, with

$$\begin{aligned}
C_1&=3P_0^3\tau^2-4P_0^3\tau+2P_0^3+P_0^2\tau^2-7P_0^2\tau+3P_0^2+3P_0\tau-1,\\
C_2&=3P_0^3\tau+2P_0^3-5P_0^2\tau-9P_0^2+P_0\tau+12P_0-4.
\end{aligned}$$

We show $C_1<0$ or $C_2>0$ on $(0,1)^2$. The resultant $\operatorname{res}_{P_0}(C_1,C_2)=-729\tau(\tau-1)^5(\tau+3)$,
the discriminants $\tau(\tau-1)^3(13\tau^2-657\tau+648)$ and $\tau(\tau-1)(13\tau^2-657\tau+648)$,
the leading coefficients and the values at $P_0=0,1$ have no root with $0<\tau<1$. So, as $\tau$
ranges over $(0,1)$, the roots of $C_1$ and $C_2$ in $(0,1)$ move continuously without meeting each
other, merging or leaving the interval, and the sign pattern of $(C_1,C_2)$ on the cells is that
at $\tau=\tfrac12$, where every cell and root has $C_1<0$ or $C_2>0$. If $C_1<0$, at $P=r_1$ the
vertex satisfies $H_1=0$ with all other constraints strict, and $P$ slightly above $r_1$ puts it in
the open square; if $C_2>0$, the same holds just below $r_2$. $\square$

### 6.2 Proof of Theorem 1

The set $I_X^\circ$ of points satisfying (F) with $h_1,h_2\in(0,1)$ and all inequalities strict is
open, by continuity in $(P,d)$. Let $d$ be a boundary point of $I_X$ in the open orthant with
$\tau<1$, and $d_k\to d$ points of $I_X$ with admissible $P_k\in(s_Y(d_k),P_Z(d_k))$. Pass to a
subsequence with $P_k\to P^\ast\in[s_Y,P_Z]\subset(0,1)$ (here $s_Y>0$ and $P_Z<1$). By continuity
the ratios of $d$ lie in $\overline Q_{P^\ast}$ and $K_c(P^\ast)\ge0$, and $d\notin I_X^\circ$.

*If $s_Y<P^\ast<P_Z$:* at least one of the constraints of (F) vanishes at $(P^\ast,d)$, or
$h_1,h_2\in\{0,1\}$. If exactly one edge constraint of the quadrilateral is active and $K_c>0$,
Lemma 6.1 puts $d$ in $I_X^\circ$, a contradiction. If $K_c=0$ is the only active constraint, then
$\partial_PK_c(P^\ast)=0$ (otherwise $K_c>0$ at a nearby $P$ and $d\in I_X^\circ$), so $d$ is on the
fold. Otherwise two constraints are active at the same $P^\ast$: two edges (a corner surface) or
$K_c$ and an edge ($\operatorname{res}_P(K_c,e)=0$).

*If $P^\ast$ is an end of the interval:* if all constraints were strict at $(P^\ast,d)$ and the
interval nonempty, $d$ would satisfy them for $P$ inside the interval near $P^\ast$, so
$d\in I_X^\circ$. Hence a constraint vanishes at $P^\ast\in\{s_Y,P_Z\}$, or $s_Y=P_Z$.

The local maximum of $K_c$ at the fold (Lemma 6.2) shows that the fold is a boundary where it cuts
the relative interior of an edge. The polynomial descriptions of the corner surfaces are the
factors of $\operatorname{res}_P$ of their two edge polynomials that vanish on the corner images
(`checks/verify_triangle.py`, items 4.5). $\square$

### 6.3 Proof of Theorem 2

$R$ is the projection of $I_X$ to the ratios: a point of $I_X$ has its ratio triple admissible at
some $P\in(s_Y,P_Z)\subset(0,1)$, and conversely, for an admissible $(\alpha,\beta,\tau,P)$, small
enough $s_X,s_Y,s_Z$ satisfy the stem bounds. Every point of $R$ is in the image of an open
square: points on an edge of $\overline Q_P$ by Lemma 6.1, the vertex $v_{11}$ by Lemma 6.4 (the
other vertices have $h_1=0$ or $h_2=0$ and are not attained). So $R$ is open. A boundary point with
$0<\tau<1$ is a limit of points of $\overline Q_{P_k}$; if $P_k\to P^\ast\in(0,1)$ it lies in
$\overline Q_{P^\ast}$ but not in $R$, so by Lemma 6.1 it is a vertex, by Lemma 6.4 not $v_{11}$, so a
vertex with $h_1=0$ or $h_2=0$, on
$\Sigma_{00}$, $\Sigma_{01}$ or $\Sigma_{10}$; if $P_k\to0$ or $1$, it lies on $\beta=1$ or
$\alpha=1$ by Lemma 6.3. $\square$

### 6.4 Proof of Corollary 3

$\Phi_X$ is continuous on $\Theta$ and $\Omega_X=\Phi_X^{-1}\big((I_Y\cup I_Z)^c\big)$, so
$\partial\Omega_X\subseteq\Phi_X^{-1}(\partial I_Y\cup\partial I_Z)$, and the image of $\Phi_X$ lies
in the open orthant. Theorem 1 for placements $Y$ and $Z$ gives $\partial I_Y\cup\partial I_Z\subseteq
Z_Y\cup Z_Z$. Each hypersurface of Theorem 1 is the zero set of a polynomial in the ratios and
the $s$; composed with $\Phi_X$ and cleared of positive denominators it is a polynomial in the
parameters, and none vanishes identically on $\Theta$ (each is nonzero at an exact rational point,
`checks/pullback_nonzero.py`). On a connected component $C$ of $\Theta\setminus Z^\ast_X$,
$\Omega_X\cap C$ has no boundary point in $C$, so it is empty or all of $C$. $\square$

## 7. Checks

All exact checks use rational arithmetic and SymPy's exact real-root isolation; the numerical
checks are reported as such.

| Script | What it checks |
| --- | --- |
| `checks/verify_triangle.py` | every identity, Gröbner basis and sign decision in the proofs of Theorems 1 and 2 (exact) |
| `checks/triangle.py` | the exact test of Lemma 3.1 and the placements at a rational point |
| `checks/crosscheck_allman2024_1.py` | agreement with the exact solver of the catalogue answer `allman2024.1` on random rational points |
| `checks/pullback_nonzero.py` | the pulled-back boundary polynomials are not identically zero (exact) |
| `checks/fast.py`, `checks/fast_vs_exact.py` | a floating-point version of the test, and its agreement with the exact one on random rational points |
| `checks/sample_boundary.py` | boundary points of $I_X$ and of $R$ found by bisection with 40-digit arithmetic lie on the listed hypersurfaces (numerical: of 700 points, 680 lie within $10^{-8}$ of one of them; the other 20 have $\tau>0.997$ and $\alpha,\beta$ within $0.011$ of $1$, where the gradients of $\Sigma_{01}$ and $\Sigma_{10}$ nearly vanish and the first-order distance is unreliable, and lie within $5\cdot10^{-6}$ of a listed hypersurface). Every kind occurs except $H_1(s_Y)=0$ and $H_2(P_Z)=0$; for $R$, the corner $(1,1)$ never occurs |
| `checks/witnesses.py` | exact boundary points on $H_1(s_Y)=0$, on $H_2(P_Z)=0$ and on the fold |
| `checks/example4.py` | Example 4 (exact) |
| `checks/montecarlo.py` | the fractions of Example 4 and of the ratio test (numerical) |
| `checks/single/check_S_image.py` | Theorem 5 (exact) |
| `checks/single/check_A_reduction.py`, `checks/single/check_A_frontier.py` | Theorems 6 and 7 and Proposition 5.7 (exact) |
| `checks/single/check_identifiability.py` | Theorems 8 and 9 (exact) |
| `checks/single/check_11n.py` | Theorem 10 (exact) |
| `checks/single/constants_table.py` | the switch points of Theorem 6 at sample values of $\rho$ |
| `checks/single/xcheck_frontier.py`, `checks/single/xcheck_mc.py` | Theorems 6 to 9 against an optimizer, dense sampling and Monte Carlo (numerical) |
| `checks/single/xcheck_11n.py` | the fraction in Theorem 10 (numerical) |

## References

- E. S. Allman, H. Baños, M. Garrote-López, J. A. Rhodes (2024). Identifiability of level-1 species
  networks from gene tree quartets. *Bull. Math. Biol.* 86:110.
  [doi:10.1007/s11538-024-01339-4](https://doi.org/10.1007/s11538-024-01339-4)
- H. Baños (2019). Identifying species network features from gene tree quartets under the
  coalescent model. *Bull. Math. Biol.* 81:494–534.
  [doi:10.1007/s11538-018-0485-4](https://doi.org/10.1007/s11538-018-0485-4)
- C. Solís-Lemus, C. Ané (2016). Inferring phylogenetic networks with maximum pseudolikelihood
  under incomplete lineage sorting. *PLoS Genet.* 12(3):e1005896.
  [doi:10.1371/journal.pgen.1005896](https://doi.org/10.1371/journal.pgen.1005896)
