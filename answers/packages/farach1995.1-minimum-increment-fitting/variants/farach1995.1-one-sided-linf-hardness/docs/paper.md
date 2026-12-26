# One-sided additive-tree fitting is NP-complete even for metric input

**Research note.** Question farach1995.1, Farach, Kannan and Warnow (1995), *A robust model for finding optimal evolutionary trees*, Algorithmica 13, 155–179, https://doi.org/10.1007/BF01188585.

## Abstract
Given a nonnegative symmetric dissimilarity M with zero diagonal, minimize the largest increase necessary to turn it into the path distances of a nonnegatively weighted phylogenetic tree. Farach, Kannan and Warnow asked whether this problem is polynomial-time solvable. We prove that deciding whether the optimum is at most 4 is NP-complete, even for integer-valued metrics with entries from a fixed finite alphabet. In a no instance the optimum is at least 9/2. Thus no polynomial-time approximation with ratio strictly less than 9/8 exists unless P = NP. The construction adapts the variable/clause layout of Agarwala et al. (1999) for two-sided fitting, but uses different one-sided interval endpoints. Its soundness uses only the distinct-label four-point inequalities. This makes a uniform shift to positive metric input possible without assuming that subtracting a constant from an arbitrary tree metric preserves nonnegative edge lengths.

## 1. Model and theorem

For n distinct labels, let T range over tree path matrices with nonnegative edge lengths and labels at leaves (zero-length pendant edges allowed). Define OPT(M) = min_T max_{i<j}(T_ij - M_ij) subject to T_ij ≥ M_ij. A labelled interior point can be converted to a leaf by adding a zero-length pendant edge. All minima exist: there are finitely many binary refinements, and the fixed-topology optimization is a feasible linear program; the star with sufficiently long equal pendant lengths is feasible.

**Theorem.** There is a polynomial reduction from 3SAT with three distinct variables per clause to symmetric integer metrics M with off-diagonal entries in {21,...,41} such that:
- satisfiable: OPT(M) ≤ 4;
- unsatisfiable: OPT(M) ≥ 9/2.

In particular the decision problem at threshold 4 is NP-complete, and approximation below 9/8 is NP-hard. The result holds even with a fixed finite distance alphabet, and with positive pendant edges in the yes witness. The argument also proves a gap for unshifted nonnegative dissimilarities.

## 2. The reduction

Let a clause j have three signed literals L_j0,L_j1,L_j2 with distinct underlying variables. For each variable i create hub h_i and two literal labels x_i^0,x_i^1; add root label v, and three labels c_jk per clause. There are N=1+3n+3m labels. A clause label c_jk targets the two literals of its clause with index other than k. Define the symmetric zero-diagonal lower-bound matrix B by the following exhaustive table for distinct labels.

| Pair | B |
| --- | ---: |
| v,h_i | 1 |
| v,literal | 7 |
| v,clause label | 0 |
| h_i,h_j (i≠j) | 2 |
| h_i, literal of i | 6 |
| h_i, literal of different variable | 10 |
| h_i,clause label | 0 |
| opposite literals of same variable | 20 |
| literals of different variables | 18 |
| c_jk, targeted literal | 7 |
| c_jk, nontargeted literal | 9 |
| two distinct labels of same clause | 2 |
| labels of different clauses | 0 |

Output M_aa=0 and M_ab=B_ab+21 for a≠b. This is a metric: all off-diagonal entries are between 21 and 41, so every triangle with distinct vertices satisfies the strict triangle inequality. Construction takes O(N²) operations and all numbers are fixed integers.

## 3. Completeness: satisfiable formulas

Pick a satisfying assignment, and denote the polarity of each false literal by bad(i). In a star of 2n rays from v, place each false literal at radius 11 and each true literal at radius 9 on its own ray. Put h_i at radius 1 on the false-literal ray of variable i. For clause j choose one true literal at index p. Put c_jp at v. For each k≠p, put c_jk at radius 2 on the ray of the third literal (the index t distinct from p and k).

Distances on the same ray are absolute radius differences; on distinct rays they are radius sums. Check all entries of B: root-hub distances are 1; root-literal distances are 9 or 11; distinct hub distances are 2; hub to own literal is 10, hub to other literal 10 or 12; opposite literals are distance 20; different-variable literals are 18, 20 or 22. All auxiliary pairs (root/hub/clause points) have distance at most 4; distinct points of the same clause have distance 2 or 4. A clause label at the root is at distance 9 or 11 from a literal. Otherwise its own target ray has distance 7 or 9, and its other target is the chosen true literal on another ray, at distance 11. A nontargeted literal cannot be on its ray and therefore has distance 11 or 13. These bounds give B_ab ≤ T_ab ≤ B_ab+4, including the case of coincident labels. This is the explicit witness, not an invocation of two-sided fitting. Attach a separate pendant edge of length 21/2 to each label at its position, then retain the connecting tree and suppress unlabeled degree-two nodes. This adds 21 to all distinct-label distances and produces positive pendant edges. The shifted instance is therefore feasible with maximum increment at most 4.

## 4. Soundness: a gap of one half

Suppose a path matrix T fits M with maximum increment 4+δ where δ<1/2. Set d_ab=T_ab−21 on distinct labels and d_aa=0. Then B_ab≤d_ab≤B_ab+4+δ, and d is symmetric. On any four distinct labels a,b,c,d', the inequality

d_ab+d_cd' ≤ max(d_ac+d_bd', d_ad'+d_bc)

holds, because each sum has been reduced by 42 from the four-point inequality for T. No claim that d is a metric is needed. All subsequent applications use distinct labels.

### 4.1. False literals are far apart

For variable i, the constraints include
d(v,h_i)≥1, d(v,x_i^b)≤11+δ, d(h_i,x_i^b)≤10+δ and d(x_i^0,x_i^1)≥20.
The four-point inequality on v,h_i,x_i^0,x_i^1 implies d(v,h_i)≤1+2δ. At least one polarity f_i also satisfies d(v,f_i)≥d(v,h_i)+10−δ. Select any such polarity as false, and declare its opposite true.

For distinct variables i,j, d(h_i,h_j)≥2. Apply the four-point inequality to f_i,v,h_i,h_j. Its left sum is at least 13−δ; the cross sum d(f_i,h_i)+d(v,h_j) is at most 11+3δ, strictly smaller when δ<1/2. Therefore the other cross sum must dominate, which gives
d(f_i,h_j)≥d(h_i,h_j)+10−δ.
Apply this in both directions. Now apply four-point to f_i,h_j,f_j,h_i. The left sum is at least 2d(h_i,h_j)+20−2δ; the cross sum d(f_i,h_i)+d(f_j,h_j) is at most 20+2δ, strictly smaller. Thus
d(f_i,f_j)≥d(h_i,h_j)+20−2δ≥22−2δ.

### 4.2. Every clause is satisfied

Suppose some clause has three false literals a,b,c. Relabel its literals so that d(a,b) is the largest of their three pair distances. Let p be the clause label targeting a,b and q the one targeting a,c. Each targeted pair has distance at most U=11+δ, and d(p,q)≥2. Four-point on p,c,a,b gives
d(p,c)+d(a,b)≤max(d(p,a)+d(c,b),d(p,b)+d(c,a))≤U+d(a,b),
so d(p,c)≤U. Four-point on p,q,a,c gives
d(p,q)+d(a,c)≤max(d(p,a)+d(q,c),d(p,c)+d(q,a))≤2U.
But d(a,c)≥22−2δ, so d(p,q)≤4δ<2, a contradiction. Every clause is satisfied.

This is a strict gap: a no instance cannot have maximum increment less than 9/2. It also applies to the unshifted matrix B and to arbitrary shifts, provided the corresponding input is admissible.

## 5. Complexity and prior work

3SAT with distinct variables in each three-literal clause is NP-complete (standard 3SAT; shorten duplicate literals, discard tautological clauses, and pad shorter clauses with fresh variables using the usual satisfiability-preserving clauses). For rational input and threshold, membership in NP follows by guessing a binary leaf-labelled topology with O(N) edges, and giving rational nonnegative edge lengths satisfying the O(N²) linear path inequalities. If a real solution exists then a polynomial-bit rational feasible solution exists by standard rational linear programming. Thus the gap above proves NP-completeness, already at fixed threshold 4. An approximation factor ρ<9/8 distinguishes yes instances (output cost ≤4ρ<9/2) from no instances (every feasible output costs ≥9/2).

Farach, Kannan and Warnow's 1995 problem asks exactly about the upward-only L∞ objective; their L1 hardness does not imply this result. Agarwala, Bafna, Farach, Paterson and Thorup (1999), *On the approximability of numerical taxonomy (fitting distances by tree metrics)*, SIAM J. Comput. 28, 1073–1085, https://doi.org/10.1137/S0097539795296334, establish NP-hardness and a 9/8 gap for the two-sided L∞ objective, with the variable-hub and three clause labels used here. Their result is closely related prior work, not a new theorem of this draft. Ma, Wang and Zhang (1999), Section 3, report NP-completeness for the one-sided objective, crediting Wu, Chao and Tang (1998). They give a quadratic-time factor-three approximation. [Ma, Wang and Zhang (1999)](https://doi.org/10.1023/A:1009837726913).

This argument chooses explicit one-sided bounds, proves the one-sided gap directly using distinct-label four-point inequalities, and establishes metric-input hardness. In particular the tempting reduction by subtracting a uniform error radius from a tree metric is invalid without additional hypotheses on pendant lengths; it is not used here. We did not locate a prior explicit statement of this one-sided gap after searching the original question, numerical taxonomy, minimum increment, and L∞ additive tree hardness; this is not a guarantee of novelty.

The cited source proof and classical NP-completeness/linear-programming facts are standard mathematical dependencies. The Lean library formalizes the exact pair bound table, shifted fit equivalence, soundness, explicit completeness layout, and gap in the four-point representation, not a mechanized theory of Turing machines, bit complexity, or graph-to-path representation. The paper's conversion of the explicit star layout to a positive weighted tree and the usual tree-metric four-point necessity are elementary geometric interpretations of those statements.

## Verification and limitations

The exact Python checker independently evaluates the construction over all two-clause polarity/order/pivot patterns on three variables and additional overlap patterns, checking 42,624 layouts and 5,322,240 distinct pair bounds. The pinned Lean build and local axiom audits passed for the gap theorem and its supporting proofs. The Palomar metadata validates against schema v0.4. Comparator, NanoDa and independent human review remain pending.
