# Covarion scope audit and a transfer of the ATR span result

**Status: mathematical research note; not a Lean target or a new formalized headline.**
This note supplies a complete ordinary mathematical argument for the stationary,
homogeneous models specified below, conditional only on the ATR span theorem in
this package. The matrix exponential, interpolation, and limiting-model bridges
have not been formalized here. No Lean compilation was performed.

The catalogue task `spin.3` asks to add ATR, SBD, and covarion models to SPIn.
The original SPIn discussion cites both Tuffley--Steel (1998) and Galtier (2001).
The word *covarion* therefore needs a model definition: Galtier also uses a
nonstationary, nonhomogeneous extension for which the result below is false.

## 1. Primary literature and repository audit

| Source | Relevant scope and prior result |
|---|---|
| [Tuffley--Steel 1998](https://doi.org/10.1016/S0025-5564(97)00081-3), Section 2.1 ([author PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/covarion.pdf)) | An on/off hidden process, an arbitrary stationary reversible observable substitution generator, and one compound generator throughout the tree. The root has its stationary law. |
| [Allman--Rhodes 2009](https://doi.org/10.1109/TCBB.2008.52), Section II and Lemma 3 ([author PDF](https://jarhodesuaf.github.io/papers/CovId.pdf); preprint 2008) | Defines nested `sCov`, `eCov`, and `Cov` models with one stationary reversible hidden generator. Lemma 3 already gives the symmetric observable two-taxon matrix used for our upper bound. Their main subject is identifiability. |
| [Galtier 2001](https://doi.org/10.1093/oxfordjournals.molbev.a003868), Methods and Data Analysis | Stationary SSRV uses a reversible base process, discrete gamma rates, and uniform class redraws. USSRV mixes SSRV and static rate variation. The application explicitly combines them with the nonstationary, nonhomogeneous Galtier--Gouy model. |
| [Casanellas--Homs--Torres 2024](https://doi.org/10.1137/23M1605302) ([author PDF](https://mat.upc.edu/en/people/marta.casanellas/23m1605302-1.pdf)) | Establishes the weighted orthogonal ATR framework and develops TN93 equations. It does not state a covarion mixture-span characterization. |
| [Casanellas et al., arXiv:2505.20526](https://arxiv.org/abs/2505.20526), forthcoming JSC, [DOI](https://doi.org/10.1016/j.jsc.2026.102610) | Studies F81/F84 mixture spaces and equations for tripods/quartets; it does not establish the arbitrary-base covarion span below. |

The original reference is [Kedzierska et al., SPIn,
2012](https://doi.org/10.1093/molbev/msr259), Discussion, p. 936.
The audit used both web search engines, exact combinations of `covarion`,
`linear invariants`, `linear span`, `space of mixtures`, and `symmetric
marginals`, and the primary papers above. No previously published statement of
the full characterization below was found. That is a bounded search result,
not a guarantee of novelty. The pairwise symmetry and the model definitions
are established literature, not new contributions.

Repository overlap was also checked. Existing directories
`allman2006.1-covarion-identifiability` and
`allman2008-gamma.3-pairwise-rate-calibration` address identification and rate
calibration, respectively. This note does not re-claim those results. It is an
extension of the current `spin.3` span task, not a new question directory.

## 2. Exact proposed statement

Let the observable alphabet have size `k >= 3`, let `n >= 1`, and fix a strictly
positive probability vector `pi`. Tree topologies and nonnegative edge lengths
may vary; there is no molecular-clock constraint. Each component has the same
observable stationary distribution `pi`, but its other parameters may vary.

For a real tensor `p` on observable leaf patterns, write `m(p)` for its total
mass, `p_i` for a singleton marginal, and `p_ij` for an ordered two-leaf table.
Define

\[
 V_\pi=\{p:p_i(a)=m(p)\pi_a\text{ for all }i,a,\quad
 p_{ij}(a,b)=p_{ij}(b,a)\text{ for all }i\ne j,a,b\}.
\]

The new ATR theorem in this package identifies its real signed span with
`V_pi`. The argument below transfers that characterization to each of:

1. Homogeneous GTR with arbitrary reversible observable generator.
2. Allman--Rhodes `sCov(c,k)`, `eCov(c,k)`, and `Cov(c,k)`, for any fixed finite
   number `c >= 1` of hidden classes, fixing only the aggregate observable `pi`.
3. The stationary homogeneous Tuffley--Steel on/off model.
4. Galtier's stationary homogeneous SSRV and USSRV cores when the underlying
   reversible base generator is unrestricted and the equal-rate limit is
   included in the closure of the chosen gamma discretization.

In each case the span is exactly `V_pi`, and the affine hull of the normalized
observable laws is exactly `V_pi` intersected with `m(p)=1`. Consequently these
models and ATR have identical observable linear invariants at fixed `pi`.
This is an equality of signed spans and affine hulls; it says nothing about
equality of convex mixture sets or individual component models.

Restrictions to a particular base submodel (for example, JC or TN93), to a
fixed eigenbasis across all mixture components, or to clock-constrained branch
lengths are not covered by the lower bound. The binary case is not asserted.

## 3. Homogeneous GTR and ATR have the same span on each fixed tree

Fix one finite tree and one ATR parameter point. Its edge matrices commute,
are reversible with respect to `pi`, and preserve the constant function.
Choose a common orthonormal eigenbasis for the inner product
`<f,g>_pi = sum_a pi_a f(a)g(a)`, starting with `f_0=1`.
For `j=0,...,k-1`, define the spectral projector

\[
 P_j(a,b)=\pi_b f_j(a)f_j(b).
\]

Then `P_0=1 pi`, `sum_j P_j=I`, `P_j P_l=0` for `j != l`, and every ATR edge
matrix has the form

\[
 M_e=P_0+\sum_{j=1}^{k-1}\theta_{ej}P_j.
\]

### A positive generator with the chosen eigenbasis

Put

\[
 C=\max_{a\ne b}\sum_{j=1}^{k-1}j\,|f_j(a)f_j(b)|,
 \qquad \varepsilon=\frac1{2(1+C)},
\]

and define

\[
 Q=-\sum_{j=1}^{k-1}(1+j\varepsilon)P_j
   =P_0-I-\varepsilon\sum_{j=1}^{k-1}jP_j.
\]

For `a != b`,

\[
 Q(a,b)=\pi_b\left(1-\varepsilon\sum_{j=1}^{k-1}j f_j(a)f_j(b)\right)
 \geq \pi_b(1-\varepsilon C)>\pi_b/2>0.
\]

Thus `Q` is a valid strictly positive-off-diagonal reversible generator.
Its rows sum to zero, and its eigenvalues are `0` and
`-(1+j epsilon)`, all distinct. If a normalization of the expected rate is
required, rescale `Q` and inversely rescale all edge times. The reset generator
`P_0-I` is standard; the perturbation above is only used to choose a simple
spectrum without changing the desired eigenvectors.

### Finite spectral interpolation

Choose any `h>0` and the `k` positive times `t_l=(l+1)h`, for
`l=0,...,k-1`. Set `z_0=1` and `z_j=exp(-(1+j epsilon)h)` for `j>=1`.
The transition matrices

\[
 E_l=e^{t_lQ}=\sum_{j=0}^{k-1}z_j^{l+1}P_j
\]

form a basis of the projector algebra: their coefficient matrix is a
Vandermonde matrix times the nonzero diagonal matrix `diag(z_j)`, and all
`z_j` are distinct. Each `E_l` is a genuine strictly positive GTR transition
matrix. Hence, for each edge, there are real coefficients with

\[
 M_e=\sum_{l=0}^{k-1}a_{el}E_l,\qquad\sum_l a_{el}=1.
\]

The second identity follows by applying the matrices to the constant vector.
The phylogenetic leaf law is multilinear in the edge matrices. Expanding all
edges therefore writes the ATR law as a finite signed combination of
homogeneous GTR laws on the same tree, all using this single `Q`, with
coefficients summing to one. At most `k` choices per edge are needed.
Conversely, powers of one reversible generator commute and are ATR matrices.
This proves equality of both spans and affine hulls on each fixed tree.

No approximation or assumption of embeddability of the original ATR edge
matrices is used here. The expansion coefficients are allowed to be negative.

## 4. A general hidden-process upper bound

Let the hidden state space be `H`, let `mu>0` be its stationary probability
vector, and let a single generator `R` satisfy

\[
 D_\mu R=R^T D_\mu.
\]

Use root law `mu` and edge transitions `exp(t_e R)`. Let `J` be the deterministic
observation matrix, with one `1` in each row, and suppose `mu J=pi`.
Every hidden-node marginal is `mu`, so every observable singleton is `pi`.
Reversibility permits rooting at either endpoint of a path. Products of the
edge semigroup along that path equal `exp(dR)`, where `d` is its total length.
The observable pair table is therefore

\[
 F_{ij}=J^T D_\mu e^{dR}J.
\]

It is symmetric because `D_mu exp(dR)` is symmetric. Thus every observable
tree law belongs to `V_pi`, and so does its real linear span. This pair formula
is already the starting point of Allman--Rhodes, Lemma 3; the tensor-span
consequence here uses linearity of marginalization.

For general `Cov`, the individual hidden classes may have different base
stationary distributions. This causes no difficulty: `pi` is the aggregate
observable marginal `mu J`, not an assertion that each class has the same
stationary base law.

## 5. GTR lies in the closure of each canonical covarion family

All limits below are limits of normalized observable pattern laws on one
fixed finite tree. The tree parameterization is a finite sum of products of
matrix entries and root probabilities, and the matrix exponential is
continuous. These observations justify the limits directly.

### 5.1 Scaled, equal-stationary, and general covarion

Fix a positive hidden-class law `sigma` and a `sigma`-reversible class generator
`S` with strictly positive off-diagonal entries. For `delta>0`, choose distinct
positive rates `r_i(delta)=1+i delta`, `i=1,...,c`, and put

\[
 R_\delta=\operatorname{diag}(r_1(\delta),\ldots,r_c(\delta))\otimes Q
             +S\otimes I,
 \qquad \mu=\sigma\otimes\pi.
\]

These are legitimate `sCov` parameters, hence also `eCov` and `Cov` parameters.
The substitution generators of different classes are distinct whenever
`c>1`; all substitution off-diagonals are positive. Class switching is
irreducible. For `c=1`, the one-class model is GTR directly.

As `delta -> 0`,

\[
 R_\delta\longrightarrow I\otimes Q+S\otimes I,
 \qquad
 e^{t(I\otimes Q+S\otimes I)}=e^{tS}\otimes e^{tQ}.
\]

At the limit, the hidden class tree and observable base tree are independent.
Summing the hidden class states gives total probability one, leaving the
original homogeneous GTR leaf law. The aggregate observable stationary law
stays exactly `pi` along the sequence. A generator trace normalization only
rescales the branch lengths and does not alter the construction.

### 5.2 Tuffley--Steel with an exactly inactive class

Rate coalescence would leave the on/off model, so use a different limit.
For `delta>0`, take

\[
 R_\delta=
 \begin{pmatrix}Q-\delta I&\delta I\\ I&-I\end{pmatrix},
 \qquad
 \mu_\delta=\left(\frac1{1+\delta},\frac\delta{1+\delta}\right)\otimes\pi.
\]

Both switch rates are positive, and one class remains exactly inactive.
As `delta -> 0`, the root is on with probability one and the on class never
switches off. The observable law is exactly the GTR law in the limit.
Every prelimit aggregate base law is `pi`.

### 5.3 Stationary Galtier SSRV and USSRV

The class law is uniform, and its reset generator has off-diagonal rates
`nu/c`. With a fixed number of equal-probability gamma categories, taking
the gamma shape to infinity makes all rates converge to one. For the
conditional-mean discretization this follows directly from

\[
 |E[X\mid A_i]-1|\leq\sqrt{c\,\operatorname{Var}(X)}=\sqrt{c/\alpha},
 \qquad P(A_i)=1/c.
\]

Thus the same independent-class limit as in Section 5.1 gives GTR. Equal-rate
convergence is also the ER limit stated by Galtier. The stationary USSRV law
is a mixture of SSRV and static-rate laws; both components obey the upper
bound and both converge to the same GTR law in the equal-rate limit. This
argument requires that the base process can range over arbitrary GTR
generators. It is not an argument for a version with its base generator
restricted to a smaller substitution model.

### 5.4 Why a limit suffices for the span

The ambient observable tensor space is finite dimensional. Every real linear
subspace is therefore closed. Since the covarion span contains each
prelimit law, it contains each GTR limit law. Combining Sections 3--5 with
the ATR span result gives

\[
 V_\pi=\operatorname{span}(\mathrm{ATR}_\pi)
       =\operatorname{span}(\mathrm{GTR}_\pi)
       \subseteq\operatorname{span}(\mathrm{Covarion}_\pi)
       \subseteq V_\pi.
\]

The same conclusion holds for every family listed in Section 2. All generators
have mass one. Applying the mass functional to any linear representation of
a mass-one tensor forces its coefficients to sum to one, yielding the stated
affine-hull characterization.

## 6. Why the nonstationary/nonhomogeneous extension is different

Galtier's Data Analysis section, pp. 869--870, expressly combines SSRV/USSRV
with a model allowing GC content to change between lineages and through time.
That extension does not satisfy the hypotheses in Section 4.

Even a nonstationary observable reset process already supplies a counterexample.
Let `Q=1 pi-I` and choose a positive root law `rho != pi`. A leaf at time `t`
has marginal

\[
 \rho e^{tQ}=\pi+e^{-t}(\rho-\pi).
\]

Unequal positive times give unequal singleton marginals. For a nucleotide
example respecting complementary base frequencies, take the order `(A,C,G,T)`
and `rho=(.4,.1,.1,.4)`, `pi=(.1,.4,.4,.1)`. The reset generator is a reversible
equal-input base process, but the process started at `rho` is nonstationary.
Adding finite stationary speed classes does not generally repair this:
the initial observable derivative is
`(sum_i sigma_i r_i) rho Q`, which is nonzero here.

Even stationarity alone is insufficient if edge generators can change and
need not commute. If `M_1` and `M_2` are two reversible transition matrices
with common stationary `pi`, a two-leaf tree can have table

\[
 M_1^T D_\pi M_2=D_\pi M_1M_2,
\]

which is symmetric exactly when `M_1` and `M_2` commute. Thus the common
homogeneous hidden semigroup is a substantive hypothesis, not a harmless
terminological choice.

These counterexamples prevent interpreting this note as a characterization
of every model described as covarion-like, or as completion of the entire
nonstationary extension. A separate linear-span problem is needed for that
broader parameter class.

## 7. Remaining formalization and submission work

The supplied Lean files prove the ATR/SBD targets described in the paper.
They currently do **not** define a hidden continuous-time covarion tree model
or prove the transfer in this note. Before adding a covarion theorem to the
paper/Palomar target list, the matching Lean development must include:

1. A hidden-state tree parameterization with deterministic observation,
   stationary root law, and a global reversible matrix exponential.
2. Its singleton and pair marginal formulas, including path contraction.
3. Simultaneous weighted diagonalization, the positive simple-spectrum
   generator construction, Vandermonde interpolation, and edge multilinearity.
4. Continuity of the finite tree law and matrix exponential, each valid-model
   limiting sequence above, and closedness of finite-dimensional spans.
5. Explicit model-domain definitions distinguishing `Cov`, `eCov`, `sCov`,
   Tuffley--Steel, stationary SSRV/USSRV, and the nonstationary extension.

The strongest defensible statement at this stage is: the full stationary
homogeneous covarion span follows mathematically from the ATR result by the
explicit arguments above; its continuous-time formal bridge remains to be
written. Preserve this distinction in the PR and submission metadata.
