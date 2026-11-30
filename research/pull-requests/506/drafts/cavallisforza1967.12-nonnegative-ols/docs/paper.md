# Nonnegative ordinary least-squares phylogenies exist for every metric

Research draft — question cavallisforza1967.12, 30 November 2026.

## Abstract

Cavalli-Sforza and Edwards (1967, p. 564) ask whether an ordinary least-squares (OLS) additive tree having no negative branch lengths can always be found. For general dissimilarities the answer is negative, already on three taxa. We prove the positive answer for every finite metric (indeed pseudometric): there is an unrooted binary topology whose *unconstrained* OLS edge-length estimate is nonnegative. More strongly, for arbitrary real symmetric dissimilarities, a globally optimal fit with nonnegative internal edges and free pendant edges is an unconstrained OLS fit on every binary refinement of its tree after zero internal edges are contracted. In the metric case this identifies the global nonnegative fit with the best unconstrained OLS fit among topologies with nonnegative OLS lengths. This does not imply that the globally best unrestricted OLS fit is nonnegative; a strict four-taxon metric gives a counterexample.

## 1. Setting and main theorem

Let X be a finite taxon set, |X| >= 3, P its unordered distinct pairs, and d in R^P any dissimilarity vector. A phylogenetic tree has leaf set X, all internal vertices of degree at least three, and no degree-two vertices. For an edge e let c_e be its cut indicator on P: one when the pair lies on opposite sides and zero otherwise. For lengths l, the fitted vector is x = sum_e l_e c_e and RSS(d,x) = sum_p (d_p-x_p)^2. A binary tree has all internal degrees three. A refinement retains old splits and resolves multifurcations.

**Theorem 1 (global refinement).** Minimize RSS over all binary topologies and lengths, subject only to internal lengths being >= 0. A minimizer exists. Contract its zero-length internal edges, obtaining U with positive internal edges and unrestricted pendant edges. On every binary refinement T of U, assign zero to new edges and retain the old lengths. This assignment is an unrestricted OLS minimizer on T.

**Corollary 2 (metric existence and optimality).** If d satisfies the triangle inequalities, every minimizer in Theorem 1 has nonnegative pendant lengths. In particular some binary topology has nonnegative unconstrained OLS lengths. The global constrained optimum over nonnegative trees equals the minimum RSS over the binary topologies whose unconstrained OLS lengths are nonnegative. Every binary refinement described in Theorem 1 attains this value. These statements hold for pseudometrics too. If all triangle inequalities on distinct triples are strict, the pendant lengths are strictly positive.

## 2. Proof of Theorem 1

The cut columns of each binary tree are independent: for a pendant edge use the three-point expression (d_ia+d_ib-d_ab)/2 with a,b chosen in the other two incident branches; for an internal edge choose one leaf in each of the four adjacent subtrees, then (d_ac+d_bd-d_ab-d_cd)/2 extracts that edge when a,b lie on one side and c,d on the other. These identities apply to signed path lengths. Thus the linear map from edge lengths to pair distances is injective. On each binary topology the objective is coercive on the closed feasible set (a product of real lines and closed half-lines), hence attains its minimum. Finitely many topologies imply a global minimizer. Contracting a zero internal edge preserves the fitted vector and produces no degree-two vertices.

Write r=d-x and g(c)=<r,c>=sum_p r_p c_p. Perturbing x along c by t gives

RSS(d,x+t c)-RSS(d,x)=-2t g(c)+t^2 <c,c>.

For directions feasible for both signs near zero, g(c)=0. For a nonnegative new length, g(c)<=0. Indeed if g(c)>0, a sufficiently small positive t strictly decreases RSS (one may choose t=g(c)/(<c,c>+1)). Old pendant edges are free and old internal edges of U have strictly positive lengths; varying each within its allowed range and resolving U by zero edges gives g(c_e)=0 for every retained edge. Any refinement split of U can be introduced with a nonnegative length while preserving the old fitted vector, so its cut correlation is <=0.

Consider a vertex v of U of degree m>=4. Deleting v partitions X into the nonempty blocks A_1,...,A_m of its incident branches. Define R_ii=0 and, for i != j, R_ij=sum_{a in A_i,b in A_j} r_{ab}, using the unordered pair residual. Each old incident cut A_i has correlation sum_j R_ij=0. Every split A_i union A_j versus its complement is a feasible internal refinement: both sides contain at least two nonempty blocks, and the resulting partially resolved tree can be made binary by inserting zero edges. Its correlation equals

sum_k R_ik + sum_k R_jk - 2 R_ij = -2 R_ij.

By one-sided optimality this is <=0, so each off-diagonal R_ij>=0. Every row sums to zero and hence all entries are zero.

Every new split in a binary refinement arises at one vertex v of U, because contracting new edges returns U, and partitions its incident blocks into two sets. Its correlation is sum_{i in S,j outside S} R_ij=0. Thus all new and all old cut columns are orthogonal to r. Any alternative signed length assignment on T changes x by a linear combination z of those columns, so <r,z>=0 and RSS(d,x+z)=RSS(d,x)+<z,z>>=RSS(d,x). This is precisely ordinary least squares on T, proving Theorem 1. In particular no selection among binary resolutions is needed.

**Algebraic certificate (Lemma 3, formalized).** In any finite coordinate space, let old and new vectors be indexed by finite sets E,F. Suppose old correlations vanish. For each new vector f, let R_f be a finite block matrix with zero diagonal and row sums zero. Suppose each row-pair expression row_i+row_j-2R_ij<=0 for i!=j, and the new correlation is the sum of R_f across some subset S_f and its complement. Then x minimizes RSS against every signed linear combination of old and new vectors. Proof: each R_f is zero by the row argument, then expand RSS as above. This is the exact finite algebraic statement used in the tree argument. The Lean draft formalizes Lemma 3, the perturbation and normal-equation identities, and the numerical counterexamples. For the use of two-sided perturbations near zero, the identical polynomial sign argument applies with sufficiently small t; the Lean helper treats the stronger hypothesis of global two-sided perturbability.

## 3. Metric pendant edges

For a binary tree at its unconstrained OLS estimate, consider the pendant edge l of leaf i. Its neighboring internal vertex has other incident branches with nonempty sets B,C. Let a,b be the mean signed fitted lengths from that vertex to leaves in B,C. The three incident cut normal equations yield zero residual sums on each of the three cross-block pairs: writing P=r(i,B), Q=r(i,C), R=r(B,C) for the three sums, we have P+Q=P+R=Q+R=0, hence P=Q=R=0. Dividing by the respective positive counts gives

l+a = mean d(i,B),  l+b = mean d(i,C),  a+b = mean d(B,C).

Consequently 2l = mean d(i,B)+mean d(i,C)-mean d(B,C). Average the triangle inequality d(b,c)<=d(i,b)+d(i,c) over B x C. It yields l>=0 (strictly positive for strict inequalities). This pendant-edge formula is also given by Hosseini and Wormald (2022, Eq. 11). Apply it to the binary refinements of Theorem 1. Old pendant lengths are retained, so the relaxed global optimum already satisfies all nonnegativity constraints. Conversely every nonnegative OLS tree is feasible for the relaxed problem. The equality of optimal objectives and Corollary 2 follow. For two taxa the single edge is d_12>=0.

For additional scope, Theorem 1 holds unchanged for strictly positive weighted squared loss by using weighted residual sums (or multiplying each coordinate by the square root of its weight). Corollary 2 extends to separable weights w_ab=q_a q_b with q_a>0 by replacing ordinary group averages by q-weighted averages: the same averaged triangle inequalities apply. No claim is made for general weighted pendant estimates.

## 4. Two necessary distinctions

**Proposition 4 (arbitrary dissimilarities).** For three taxa set d_12=d_13=1, d_23=3. The only reduced topology is the three-leaf star. The unique exact signed fit has lengths (-1/2,3/2,3/2). Since RSS=0 is achievable, every unconstrained OLS fit has the negative first length. Thus the unqualified universal assertion fails, even for positive symmetric dissimilarities. This example violates the triangle inequality.

**Proposition 5 (global signed optimum).** On four taxa set d_12=d_34=3 and every other off-diagonal entry to 2. This is a strict metric. On split 12|34 the lengths 3/2 on all pendants and -1 on the internal edge give zero RSS. No nonnegative additive tree fits the matrix exactly: its three quartet pair sums are 6,4,4, and in a nonnegative tree the maximum occurs at least twice. Equivalently, on split 12|34 the equations force internal length -1, while on each of the other two splits the equality of the cross pair sums is contradicted. This disproves the stronger claim that a globally best unrestricted fit must have a nonnegative realization.

## 5. Algorithmic implications

An exact finite algorithm is: enumerate the (2n-5)!! binary topologies; solve the convex quadratic fit with only internal inequalities; choose the global least RSS; contract zero internal edges; return any binary resolution. Theorem 1 guarantees that the returned signed OLS solution equals the chosen fit; for metric data it is feasible for all edges. Alternatively, enumerate OLS fits and discard negative estimates: Corollary 2 shows that this list is never empty for metric data and contains a globally optimal nonnegative fit. Neither algorithm is claimed polynomial. A certificate for a proposed global relaxed optimum checks retained edge normal equations and cross-block residuals at every contracted vertex; these certify unrestricted OLS on all its refinements, but do not certify global optimality across unrelated topologies. In practical local search, a nonzero block residual at a polytomy with old correlations zero gives a strictly improving nonnegative pair refinement by the proof (some R_ij<0). This provides a local escape test, not a polynomial-time global search guarantee.

## 6. Literature and novelty boundary

Cavalli-Sforza and Edwards, *Phylogenetic analysis: Models and estimation procedures*, Evolution 21 (1967), 550–570, p. 564, DOI 10.1111/j.1558-5646.1967.tb03411.x, explicitly pose the question for ordinary unrestrained estimates on a topology. Their broader discussion allows distances without metric representation. We separate dissimilarity, metric, and globally unrestricted topology optimization interpretations.

Hosseini and Wormald, *Semi-labeled unrooted binary tree optimization subject to nonnegativity*, Networks 80 (2022), 249–263, DOI 10.1002/net.22090, Eq. 11 and Lemma 1, establish nonnegative OLS pendant estimates for metric input and the existence of a sign-correcting NNI around a negative internal edge. Section 3.2 explicitly notes the potential of other edges becoming negative after such a move. The present global-refinement proof is different from an NNI sign-fixing heuristic. Felsenstein, *An alternating least squares approach to inferring phylogenies from pairwise distances*, Systematic Biology 46 (1997), 101–111, treats constrained optimization. Neither source was found to state the universal global-refinement result. Novelty is provisional, not a claim of exhaustive bibliographic coverage.

## 7. Verification and scope

Mathematical status: Claimed, subject to independent review. The proof above is complete at the paper level, including existence, all leaf counts, and the two interpretations. The uncompiled Lean draft is not kernel-verified. It encodes the algebraic refinement certificate and its normal-equation argument, scalar pendant implication, and both exact counterexamples. The finite tree topology enumeration/coercivity and the identification of tree cut vectors with the block hypotheses are proved in the manuscript, not yet formalized in Lean. No proof of those bridges is asserted in Lean. Palomar files are a candidate submission layout, not a validated submission. The Challenge and Solution declare identical theorem statements; only the Challenge intentionally uses sorry. No automated compilation or Comparator result is claimed.
