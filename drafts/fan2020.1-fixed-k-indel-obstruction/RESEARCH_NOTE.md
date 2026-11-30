# Candidate proof: fixed global word spectra under TKF91

Status: retained derivation history. The current manuscript replaces the regeneration/local-limit route below with the simpler buffered-triple and elementary conditional-binomial smoothing proof. See docs/paper.tex for the current claim and COVERAGE.md for formal scope.
Question: `fan2020.1`, with direct bearing on `xue2026.5`.

## Proposed main statement

Fix a finite alphabet A with strictly positive composition pi, a deletion rate mu>0, a substitution process preserving pi, an integer K>=1, and two finite rooted trees T1,T2 on the same finite set of labelled leaves. Every pendant edge has strictly positive length. The insertion rate is lambda=rho*mu, and rho increases to 1. At the root use the ordinary TKF91 equilibrium: M has law (1-rho)rho^m, and, conditional on M=m, its letters are independent with law pi. The substitution and indel parameters may be known to the estimator.

At each leaf observe the complete global counts of every word of lengths 1,...,K. It is permissible also to reveal the root length M, all leaf lengths, and any fixed number B of leading and trailing letters. Let L_i(rho) be the law of this enlarged observation under Ti. Then there is delta>0 such that, for all rho sufficiently close to 1,

    sum_x min(L_1(rho)(x), L_2(rho)(x)) >= delta.

Consequently limsup TV(L1,L2)<1. Every randomized test has a sum of its two error probabilities at least delta. This rules out consistent topology or metric reconstruction on any parameter class containing these two trees from this fixed finite global summary. It does not concern growing K, growing numbers of independent loci, or blockwise summaries.

A separate fixed-root-length version holds when rho in (0,1] is fixed, M=m tends to infinity, and the two trees have the same root-to-leaf length for every labelled leaf. Uniform ultrametric height is one sufficient case. That experiment is not the source's stationary-root experiment and must remain separately labelled.

## 1. Independent root families

Label each root mortal site by its root index and label every later insertion with its parent's index. Give the immortal link and its descendants label zero. Because insertion is immediately to the parent's right, the descendants of each root label form one consecutive block, even when its original site dies. The leaf string is the concatenation

    W_0,v W_1,v ... W_m,v.

Here W_0 is the word tuple descended from the immortal link. The tuples W_j=(W_j,v)_v, j>=1, are iid, and are independent of W_0. Independence follows from independent event clocks for the disjoint families. At internal tree nodes each family is duplicated, but this creates dependence only between the different leaf components of the same W_j. Root letters are iid pi.

For any fixed finite tuple of words w=(w_v)_v, P(W_j=w)>0. One witness holds a single original site unchanged on all internal edges, then on each pendant edge performs a finite birth/death sequence realizing the desired output. Empty words are allowed. Birth letters have full support. The probability of each fixed finite witness is bounded below uniformly for rho in a sufficiently small compact left neighbourhood of 1.

The joint total length of a root family has a finite exponential moment, uniformly on that neighbourhood. A pure-birth Yule process with rate mu dominates each finite-time branch. Branch duplication on a fixed finite tree preserves a sufficiently small exponential-moment interval, by induction through its finitely many vertices. This also covers W_0, whose extra immortal births form a finite-time immigration process. Finite word probabilities and exponential moments depend continuously on rho; coupling event clocks, or finite-state truncation under the uniform exponential bound, proves this.

For one leaf v, conditional on the genealogy and output length, letters in W_j,v are iid pi. A birth receives an independent pi letter; any surviving original letter starts in pi; substitution preserves pi. Thus

    E |W_j,v| = a_i,v(rho) = exp[-mu(1-rho)t_i,v],

and conditional on its length the word has product composition pi. Dependence across leaves is unrestricted here.

## 2. The integer circulation coordinates

Use the directed de Bruijn graph G_K. Its vertices are words of length K-1 and its edges are words of length K; the tail and head delete the last and first letter, respectively. For K=1 there is one vertex and |A| loops. The number of independent integer circulation coordinates is

    d = |A|^K - |A|^(K-1) + 1.

Fix a symbol a, the state s=a^(K-1), and an undirected spanning tree F of G_K with its inherited edge orientations. A closed word path starting and ending at s has edge counts c satisfying Bc=0. Projection to the edges outside F is a bijection from the integer circulation group ker_Z B onto Z^d. Indeed, reduced incidence on a tree has determinant +/-1; for any choice of the non-tree edge counts the remaining tree flows are uniquely obtained by cut sums, and are integers.

Each integer circulation is a difference of two strictly positive integer circulations: add a sufficiently large multiple of the all-ones circulation. The all-ones vector is a circulation because the de Bruijn graph has equal in- and out-degree. Each positive circulation has connected support and therefore has an Euler tour starting at s. In particular, for each coordinate j, there are closed words u,u' with projected edge-count vectors r,r+e_j. They can be chosen arbitrarily long by adding the all-ones circulation to both.

For n leaves, take the direct product: total rank D=n*d. Word tuples provide adjacent support witnesses in each one of these D coordinates while leaving the others unchanged.

## 3. Regeneration gives iid vectors with full lattice support

Begin in suffix s at every leaf. Append the iid root-family word tuples in order. Declare a regeneration whenever W_j is exactly the marker tuple (a^L)_v, where L>=max(K,B,1). Every such emission resets every suffix to s. Its probability p_i(rho)>0 is uniformly bounded below. Inter-regeneration root-family counts tau are geometric, so independent cycles are obtained.

For each cycle let R be its projected K-mer increment vector and Y=(tau,R) in Z^(D+1). Cycles are iid. They have a uniform exponential moment: for small positive theta,

    E[e^(theta*(1+total word length)) 1_{W != marker}] < 1,

uniformly near rho=1, and the cycle moment generating function is bounded by a convergent geometric series.

The support of Y has adjacent points in every coordinate. A marker alone and an empty emission followed by the marker give (1,r0) and (2,r0), differing by the duration basis vector. For a circulation coordinate, use the two long Euler words from Section 2 as the first emission and the marker as the second. Neither first emission is itself the marker. The two resulting cycle vectors have duration two and rewards differing by precisely e_j. Each finite witness has uniformly positive probability.

Hence the covariance matrix of Y is positive definite (a zero-variance linear functional must agree on the adjacent pairs and so vanish). It remains uniformly positive definite near rho=1 by continuity. The cycle distribution has the whole integer lattice as its span; in particular there is no unaccounted parity or flow restriction.

## 4. Identify the cycle drift correctly

It is not legitimate to apply Wald's identity directly to raw word counts, because cycle termination depends on emitted letters. Instead consider the finite suffix chain. Its transition matrix is strictly positive: any desired suffix tuple can be emitted. Its unique stationary distribution has marginal pi^(K-1) at every leaf, since appending an independent iid-pi word preserves this marginal, including when the word is empty.

Under this invariant distribution, the expected count increment of K-word w at leaf v is

    a_i,v(rho) * pi_w.

The regeneration reward identity now gives

    E R = E tau * b_i(rho),

where b_i(rho) is the restriction of (a_i,v(rho)*pi_w) to the selected circulation coordinates. One direct proof defines the invariant occupation measure by expected visits in a regeneration cycle divided by E tau, verifies its invariance by telescoping, and uses uniqueness. Each step's inclusion in the cycle depends only on previous emissions, so conditioning on its starting suffix gives the reward identity.

In particular, with b_* equal to the projected vector (pi_w) repeated at every leaf,

    b_i(rho) = b_* + O(1-rho).

For the fixed-root-length statement and matched root-to-leaf heights, b_1(rho)=b_2(rho) exactly.

## 5. Uniform lattice local limit estimate

Use the multivariate iid lattice local limit theorem with adjacent support witnesses (Davis and McDonald 1995, Theorem 2.1; its fixed-distribution form is restated as Theorem 2 in Fan, Legried and Roch 2022). Its parameter-uniform form follows here either by the triangular-array theorem or by the usual Fourier inversion proof: the uniform exponential moment gives a uniform cubic expansion at the origin; the adjacent support witnesses give a uniform modulus gap on the complement of every neighbourhood of 2pi*Z^(D+1); covariance is uniformly positive definite. Thus, writing ell independent cycles,

    ell^((D+1)/2) P(sum_{j<=ell} Y_j = y)
      = phi_{Sigma_i(rho)}((y-ell E Y)/sqrt(ell)) + o(1),

uniformly in y and rho near 1. The o(1) is uniform as ell tends to infinity. This is a classical analytic ingredient, not a new local-limit theorem. Any formal package must state whether it encodes this ingredient or treats it as cited mathematical background.

Take m in [1/(1-rho),2/(1-rho)]. For candidate i choose every integer ell in a fixed window of width c*sqrt(m) about m/E tau_i. For every integer z in a fixed D-dimensional box of radius c*sqrt(m) about m*b_*, the point y=(m,z) lies within a bounded standardized distance of ell*E Y_i. Indeed, m*(b_i-b_*)=O(1), and the duration rounding/window contributes only O(sqrt(m)). The normal density is uniformly positive on this compact standardized region. Each ell therefore contributes at least c_i*m^(-(D+1)/2).

The events that the ell-th regeneration occurs at root-family index m are disjoint as ell varies. Summing the Theta(sqrt(m)) contributions yields

    P(projected counts=z, regeneration at m) >= c'_i*m^(-D/2).

## 6. Convert to actual observable counts and mix over root length

Condition W_0 to be exactly a^L at every leaf. This has uniformly positive probability and is independent of the mortal families. Actual leaf strings now have prefix a^L. Ending at a regeneration gives suffix a^L. The observed K-mer counts are the closed-path circulation counts plus the fixed prefix contribution (L-K+1) copies of a^K per leaf. The projection is injective, so every z in the central box gives a different observable vector. There are Theta(m^(D/2)) such z, and both candidate models place at least c*m^(-D/2) mass at each one. Their conditional laws therefore have overlap bounded below by one positive constant.

The same data points also fix the first/last B letters. Counts of every word shorter than K and all leaf lengths are determined by K-mer counts and the fixed boundary suffix: sum K-word counts by their length-j prefix, then add the final K-j boundary starts; total length is total K-mer count plus K-1. Thus the overlap survives all the extra observations in the theorem.

Finally, the two models have the identical root-length weights (1-rho)rho^m. The weight of m in [1/(1-rho),2/(1-rho)] tends to e^(-1)-e^(-2)>0. Reveal M first; the overlap of the resulting laws is the weighted average of the conditional overlaps and remains positive. Forgetting M cannot decrease overlap. A fixed number r of independent replicate observations also retains overlap at least delta^r by product domination. No claim is made when r tends to infinity.

## Sources checked

- Fan, Legried, Roch (2020), https://arxiv.org/abs/2005.11625 and DOI 10.1007/s11538-020-00801-3. Theorem 1 is a two-leaf *length-only* result under stationary roots as lambda increases to mu. Section 1 explicitly proposes k-mer applications.
- Fan, Legried, Roch (2022), https://arxiv.org/abs/2010.14460, DOI 10.1214/22-AAP1805. Their all-fixed-k theorem concerns substitution-only CFN. Their regeneration/local-CLT architecture is credited; the present candidate extension uses independent indel families and a variable-length circulation lattice.
- Xue, Legried, Fan (2026), https://arxiv.org/html/2410.09620v2, DOI 10.1177/15578666261504447. Introduction explicitly states the extension to TKF91 k-mer counts as conjectural. Its positive estimators concern the number of independent samples tending to infinity, a different experiment.
- Davis, McDonald (1995), DOI 10.1007/BF02218051, Theorem 2.1. Primary preprint located at https://www.stat.purdue.edu/research/technical_reports/pdfs/1993/tr93-41.pdf (retrieval pending).

## Outstanding review/formal work

1. Independently audit the regeneration drift identity and variable-length lattice basis.
2. Verify the uniform local-limit statement against the full classical theorem or include its short Fourier proof.
3. Decide the precise Lean scope. A finite overlap lemma alone would not be a Lean formalization of the TKF91 theorem. The CTMC/family construction, circulation realization, regeneration probabilities and local-limit bridge must be distinguished explicitly from any formal core.
4. Check source/later literature for priority before marking the catalogue claimed.


## November 30 continuation: exact binomial and countable bridges

The initial mode-by-Chebyshev route was replaced by the recurrence invariant `(4m+1) p(2m,m)^2 ≥ 1`. Its induction is the exact polynomial identity `(2m+1)^2(4m+5) − (2m+2)^2(4m+1) = 1`; odd modes equal the next even mode. This closes the all-size central estimate without needing a separate binomial moment/cardinality formalization. Exact ratios, reflection and explicit window arithmetic yield precisely the paper constants.

The finite smoothing target now uses a literal finite outcome space and an injective baseline-plus-count map. The new countable layer retains histories of unbounded size and assumes a genuine normalized `HasSum` law. It proves all necessary summability, the observed-law normalization and the shared-box overlap. Thus a conditional coordinate-function inequality is no longer presented as a normalized experiment.

The declared scope increased from 44 to 89 source-reviewed, uncompiled targets. Appendix A.1–A.3 states the precise new bridges. Independent exact checks verify recurrence invariants, ratio products, reflections, concrete pushforwards and a geometric unbounded-history example with exact tail bounds. Separate floating-point sanity checks exercise the explicit exponential estimates.

Remaining work is concentrated in the actual TKF91-to-tagged-mixture construction, all-size Euler/circulation realization, model-specific moment/good-event estimates, and final equilibrium asymptotics. These are still paper-level and are not replaced by hidden axioms or unproved local-probability hypotheses. No Lean, kernel, Comparator or NanoDa run was performed.
