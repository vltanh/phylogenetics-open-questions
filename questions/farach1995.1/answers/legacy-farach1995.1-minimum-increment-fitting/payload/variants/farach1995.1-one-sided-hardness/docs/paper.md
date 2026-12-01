# Strong NP-completeness of one-sided infinity-norm additive-tree fitting

**Question:** farach1995.1. **Verification:** all eight Lean targets passed the pinned build and local axiom audits.

## Abstract
Farach, Kannan and Warnow (1995) asked whether minimum-increment additive-tree fitting under the infinity norm is polynomial-time solvable. We give a direct reduction from 3-SAT, adapting the geometric gadgets of Agarwala et al. (1999) for symmetric fitting. The one-sided decision problem is strongly NP-complete already at budget 4, for a complete symmetric nonnegative integer dissimilarity matrix whose entries belong to {0,2,6,7,9,10,18,20}. Unsatisfiable instances have optimum at least 49/12. Thus approximation factors strictly below 49/48 are NP-hard. No negative edge lengths or subtraction of pendant lengths is used. A quadratic-time 6-approximation and a polynomial-time (3+epsilon)-approximation for any fixed epsilon>0 follow from the published 3-approximation for symmetric fitting. We distinguish the original nonnegative-dissimilarity problem from a strict metric-input variant.

## 1. Model and main result
For a finite taxon set X, a symmetric rational matrix M with zero diagonal and nonnegative entries, and rational K >= 0, ask whether a tree with nonnegative real edge lengths, with each taxon labelling a leaf, has path distances d satisfying
    M_ab <= d_ab <= M_ab + K (a != b).
Zero-length edges are permitted, including leaf attachments. The objective I(M) is the infimum of feasible K. Four-point inequalities below allow repeated labels in the quantification:
    d_ab + d_cd <= max(d_ac + d_bd, d_ad + d_bc).
These hold for every path metric, as do nonnegativity, symmetry and the triangle inequality. Our completeness witnesses are actual trees.

**Theorem 1.** There is a polynomial-time transformation from 3-SAT with three distinct variables per clause to M such that (i) satisfiable formulas give I(M) <= 4; (ii) unsatisfiable formulas give I(M) >= 49/12. The decision problem at K = 4 is strongly NP-complete. In particular no polynomial-time approximation algorithm with constant factor strictly below 49/48 exists unless P = NP.

The fixed-threshold statement is the answer to the original question (unless P = NP). The strict-positive-branch variant also has a constant promise gap as discussed below. We do not assume the input satisfies the triangle inequality, which the original formulation does not require.

## 2. Reduction: complete matrix, not just partial intervals
Take n >= 2 variables (add an unused variable if necessary) and m clauses. Write a literal as (i,b), b in {0,1}; its opposite is (i,1-b). Each clause j is an ordered triple L_j(0), L_j(1), L_j(2) of literals with distinct underlying variables. There are 1+3n+3m taxa: v, h_i, x_(i,b), and c_(j,k) for k in {0,1,2}. Set the diagonal to zero, extend symmetrically, and use the following table for distinct taxa:

| Pair | M |
|---|---:|
| v, h_i or c_(j,k) | 0 |
| v, x_(i,b) | 7 |
| h_i, h_l, i != l | 2 |
| h_i, x_(i,b) | 6 |
| h_i, x_(l,b), i != l | 10 |
| h_i, c_(j,k) | 0 |
| x_(i,0), x_(i,1) | 20 |
| x_(i,b), x_(l,e), i != l | 18 |
| c_(j,k), x_L if L = L_j(l) for some l != k | 7 |
| c_(j,k), all other literal taxa | 9 |
| c_(j,k), c_(j,l), k != l | 2 |
| c_(j,k), c_(j',l), j != j' | 0 |

The construction takes O((n+m)^2) arithmetic operations, and all numeric inputs are bounded constants. In contrast to reducing symmetric fitting by subtracting leaf lengths, we change the *input constraints*, and the witness tree has nonnegative edges throughout.

## 3. Completeness (budget 4)
Given a satisfying assignment, make a star with one separate ray for each literal. Put the false literal of variable i at depth 11 and the true literal at depth 9. Place h_i at depth 1 on the false ray. Place v at the origin. For clause j select an index s of a true literal. Place c_(j,s) at the origin. For each k != s, let l be the unique index distinct from k and s; place c_(j,k) at depth 2 on the ray of L_j(l). Subdivide edges at named positions and attach each label with its own zero-length pendant edge; this converts coincident or internal labels into leaves.

Distances on distinct rays are sums of depths; on one ray they are absolute differences. The following are the full interval checks, in the order of Section 2:
1. v-h=1 and v-c in {0,2}; v-x in {9,11}.
2. h-h=2; own h-x=10, other h-x in {10,12}; h-c lies in [0,3].
3. Opposite literals are on distinct rays with distance 20. Distinct variables have distance in {18,20,22}.
4. A clause label at the origin has distance 9 or 11 to every literal. A noncentral clause label at depth 2 lies on the ray of an included literal (an index different from k), giving distance 7 or 9 to that literal. Its distance to the selected true literal, also included, is 11. These are the two included literals, since variables within a clause are distinct. Every other literal lies on a different ray, at distance 11 or 13. A central clause label has distance 9 or 11 to excluded and unrelated literals as well. Thus included distances are in [7,11] and all others in [9,13].
5. Within a clause the three label distances are 2,2,4, since the two noncentral labels occupy distinct rays. Across clauses the distances lie in [0,4].

Every interval is respected with K=4. This argument covers all pairs, including cross-clause pairs and coincident labels.

## 4. Soundness with a gap
Suppose a feasible tree exists at K=4+delta, with 0 <= delta < 1/12. Write d for its path distances. The matrix gives the following inequalities:
    d(x_i0,x_i1) >= 20
    d(h_i,x_ib) <= 10+delta
    d(v,x_ib) <= 11+delta
    d(h_i,h_l) >= 2 (i != l)
    d(c_jk,x_Ljl) <= 11+delta (k != l)
    d(c_jk,c_jl) >= 2 (k != l).
The omitted matrix bounds are not needed for soundness.

**Lemma 2 (hub depths).** For every i, 1-2delta <= d(v,h_i) <= 1+2delta.
Proof: Four-point on (v,h_i,x_i0,x_i1) gives
    d(v,h_i)+20 <= max_b (d(v,x_ib)+d(h_i,x_i(1-b))) <= 21+2delta.
For j != i, the triangle inequality and d(h_i,h_j)>=2 give d(v,h_i) >= 2-d(v,h_j) >= 1-2delta.

**Lemma 3 (false literal depths).** Select f_i in {0,1} maximizing d(v,x_ib), ties arbitrary, and declare x_if_i false. Write F_i=x_if_i. By the same four-point inequality,
    20+d(v,h_i) <= d(v,F_i)+10+delta.
Hence 11-3delta <= d(v,F_i) <= 11+delta.

**Lemma 4 (false literals separate).** If i != l, d(F_i,F_l) >= 22-10delta.
Proof: Four-point on (h_i,h_l,v,F_i) gives
    13-3delta <= d(h_i,h_l)+d(v,F_i)
       <= max(d(h_i,v)+d(h_l,F_i), d(h_i,F_i)+d(h_l,v)).
The second argument is at most 11+3delta, strictly smaller than 13-3delta. Therefore d(h_l,F_i) >= 12-5delta. Apply four-point on (v,F_l,h_l,F_i):
    23-8delta <= d(v,F_l)+d(h_l,F_i)
       <= max(d(v,h_l)+d(F_l,F_i), d(v,F_i)+d(F_l,h_l)).
The second argument is at most 21+2delta, strictly smaller than 23-8delta. The first is therefore at least 23-8delta, implying d(F_i,F_l) >= 22-10delta by Lemma 2 and symmetry.

**Lemma 5 (all-false clause impossible).** Suppose clause j contains only false literals. Fix k; let l,u be the other two indices. Their variables are distinct, so Lemma 4 applies to Y=x_Ljl, Z=x_Lju. Four-point gives
    d(v,c_jk)+d(Y,Z)
       <= max(d(v,Y)+d(c_jk,Z), d(v,Z)+d(c_jk,Y))
       <= 22+2delta.
Thus d(v,c_jk)<=12delta for every k. But the triangle inequality yields d(c_j0,c_j1)<=24delta<2, contradicting the lower bound 2. Hence every clause has a true literal under the assignment defined in Lemma 3.

This proves soundness for the entire interval 0<=delta<1/12, not merely for the exact decision threshold. No feasible K<4 exists for an unsatisfiable formula either, since feasibility is monotone in K. Consequently I(M)>=4+1/12=49/12 for unsatisfiable inputs.

## 5. Complexity and consequences
Membership in NP: suppress unnecessary degree-two vertices and unlabeled leaves, and refine multifurcations with zero-length edges if desired. A guessed tree has O(|X|) edges and an explicit rational linear feasibility system: edge variables >=0 and two linear path-sum inequalities per pair. If feasible over the reals, it has a rational solution of polynomial bit length by the standard rational linear-programming certificate theorem (equivalently, use a basic feasible solution after adding slack variables). Checking the tree and path sums takes polynomial time. The numerical inputs in the reduction are bounded by 20 with fixed K=4, proving strong NP-completeness. The gap implies the claimed 49/48 inapproximability: any algorithm of factor rho<49/48 has output <=4rho<49/12 on satisfiable instances and >=49/12 otherwise.

**Corollary (positive leaf distances/branches).** Replace every zero off-diagonal entry of the matrix by epsilon=1/64. For a yes instance, give each labelled leaf an additional edge length epsilon/2, so all off-diagonal distances increase by epsilon; all intervals are respected at K=4+epsilon. Contract any zero-length internal edges before adding the positive pendant edges. For a no instance the same soundness proof remains valid: the six categories of constraints used in Section 4 have positive M and are unchanged. Thus the promise gap is preserved at threshold 4+epsilon, even with positive input entries and strictly positive edges (multifurcations allowed). A triangle-inequality restriction on the input is not proved here.

**Proposition (algorithmic upper bound).** Let E be the optimum symmetric L-infinity error against M. Every one-sided solution of budget K also has symmetric error <=K, so E<=I(M). Use the O(|X|^2) 3-approximation for symmetric fitting of Agarwala et al., obtaining a tree T and actual error e<=3E. Extend every labelled pendant edge by e/2. Then each distinct-pair path distance increases by e, so M<=d_new<=M+2e. This is a 6-approximation, including the zero-error case. It never requires subtracting a branch length.

**Proposition (improved approximation, 3+epsilon).** For a trial budget K>=0 define the off-diagonal centered matrix D_ab=M_ab+K/2, D_aa=0. Obtain a symmetric 3-approximate tree T for D, with actual maximum absolute error e. If e>3K/2, then the optimal symmetric error exceeds K/2, hence no one-sided solution at budget K exists. If e<=3K/2, extend every labelled pendant edge by max(0,e-K/2)/2. For distinct pairs the new distance lies in
    [M_ab+K/2-e+max(0,e-K/2), M_ab+K/2+e+max(0,e-K/2)]
    subset [M_ab, M_ab+3K].
This follows by the two cases e<=K/2 and e>K/2. Thus a rejection certifies infeasibility at K, and acceptance constructs a feasible tree at budget 3K. All K>=I(M) are accepted (the minimum is attained, since there are finitely many reduced tree topologies and each has a closed linear feasibility system with bounded feasible edge lengths after suppressing redundant edges).

For exact-zero testing, nonnegative symmetric zero-diagonal matrices are path pseudometrics of nonnegatively weighted trees exactly when they satisfy the triangle and four-point inequalities, by the standard four-point tree-metric characterization (identify zero-distance taxa, then attach separate zero-length leaves). Let V be the maximum of zero, every triangle violation M_ab-M_ac-M_cb, and every four-point violation M_ab+M_cd-max(M_ac+M_bd,M_ad+M_bc). If V=0 then I=0; the symmetric 3-approximation returns an exact fit. If V>0, every increment fit has K>=V/2: the left sides of these violated inequalities can only increase, and each right side is a sum of two entries each increasing by at most K. Set l=V/2 and u=max_ab M_ab. A star with leaf lengths u/2 shows I<=u, so u is accepted. Bisection maintains l<=I and u accepted: test K=(l+u)/2; on rejection replace l, otherwise replace u and retain its returned tree. It is not necessary for u to be an upper bound on I after acceptance. Stop at u<=(1+epsilon/3)l, then the returned tree has increment at most 3u<=(3+epsilon)I. For rational input, V is computable in O(N^4) comparisons and arithmetic operations and, if positive, has polynomial bit length; log(u/l) is polynomial in input length. The number of bisections is O(log(u/l)+log(1+1/epsilon)) for fixed positive epsilon. The symmetric fitting algorithm is polynomial-time for rational inputs, and all pendant shifts are nonnegative. This transfers the symmetric approximation guarantee to one-sided fitting. Ma, Wang and Zhang give a direct factor-three one-sided algorithm. [Ma, Wang and Zhang (1999)](https://doi.org/10.1023/A:1009837726913).

## 6. Prior work and verification boundary
Farach, Kannan and Warnow, *A Robust Model for Finding Optimal Evolutionary Trees*, Algorithmica (1995), DOI 10.1007/BF01188585, and the 1993 STOC precursor (DOI 10.1145/167088.167132), pose the one-sided infinity-norm question. Section 7 of the precursor explicitly distinguishes it from the L1 minimum-increment problem. Agarwala, Bafna, Farach, Paterson and Thorup, *On the Approximability of Numerical Taxonomy (Fitting Distances by Tree Metrics)*, DOI 10.1137/S0097539795296334, Section 5, prove the symmetric fitting hardness and stronger symmetric approximation gap using the variable and clause gadgets reused here. Their 1997 report is at https://www.dcs.warwick.ac.uk/reports/cs-rr-330.pdf. M. Thorup's 2022 survey, DOI 10.4230/LIPIcs.SWAT.2022.3, discusses the symmetric fitting landscape. Credit for the gadget belongs to Agarwala et al.; the new argument is its explicitly completed one-sided matrix and independent four-point soundness/gap, not the original gadget. Repository prior work: research/notes/GENE_TREE_ESTIMATION_ROUND2.md and PR #152 record an invalid pendant-subtraction approach. Ma, Wang and Zhang (1999), Section 3, report one-sided NP-completeness and give an O(n²) factor-three approximation. [Ma, Wang and Zhang (1999)](https://doi.org/10.1023/A:1009837726913).

Lean declarations `completeness_table`, `starDist_self` and `starDist_comm` express the entire Section 3 pair-interval table with nonnegative star coordinates, diagonal zero and symmetry; `gap_soundness` formalizes Lemmas 2–5 using exactly the six inequalities displayed in Section 4; `interval_shift`, `centered_interval_shift`, `triangle_violation_lower` and `fourpoint_violation_lower` formalize the interval and violation inequalities in the two approximation arguments. The graph realization of star coordinates by subdividing rays and attaching leaf labels is described in the paper rather than formalized as a graph-theoretic construction; the implication from tree paths to four-point inequalities, rational LP certificates, the external complexity-theoretic NP facts and the published approximation algorithm are likewise mathematical or cited steps. The pinned Lean build and local axiom audits passed for all eight constructive and scalar targets. Comparator and NanoDa validation remain pending. The independently executed exact checker covered 2,250,192 pair-interval comparisons (three and four variables, one and two clauses), and the checked file's Git blob SHA was f4f98036ff533808f9285549c0d7059e6682aac5, identical to the remote file.
