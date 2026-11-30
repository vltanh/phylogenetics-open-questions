# A fixed-gap reduction for minimum-increment additive tree fitting

**Catalogue question:** `farach1995.1` (Farach, Kannan and Warnow, 1995).  
**Status:** Claimed (mathematical answer; literature resolution credited). Lean is an uncompiled proof draft.

## Abstract

Minimum-increment fitting requires a nonnegatively weighted phylogenetic tree whose pairwise distances dominate the observed dissimilarities, minimizing the maximum increase. The question of polynomial-time exact fitting was asked in 1995. Later literature reports NP-completeness and gives a quadratic-time 3-approximation. We supply an explicit bounded-integer, positive-off-diagonal gap reduction from 3-SAT, adapted from the variable-and-clause gadget of Agarwala et al. for the two-sided objective. The reduction never subtracts weights from fitted trees. A satisfiable formula has increment at most 400; an unsatisfiable one has no fit with increment at most 402. Thus the one-sided decision problem is NP-complete, even at a fixed budget, and approximation with ratio at most 201/200 is NP-hard. The construction is for nonnegative dissimilarities, not necessarily metric input.

## 1. Model and provenance

Given a symmetric nonnegative matrix D with zero diagonal, minimize max_{x,y}(d(x,y)-D(x,y)) over additive tree distances d satisfying d >= D. Zero-weight internal edges are allowed; input dissimilarities are not required to satisfy the triangle inequality. Equivalently, by the classical four-point characterization, d is a nonnegative symmetric pseudometric satisfying the triangle inequality and the four-point condition. Positive off-diagonal D ensures any feasible d separates distinct labels. In a tree representation, labelled internal points may be turned into leaves by adding zero-length edges and multifurcations may be refined by zero-length edges.

Farach–Kannan–Warnow asked the one-sided L-infinity question (Algorithmica 13, 155–179, 1995, DOI 10.1007/BF01188585). Agarwala–Bafna–Farach–Paterson–Thorup, SIAM J. Comput. 28, 1073–1085 (1998), DOI 10.1137/S0097539795296334, proved a 3-approximation and hardness below 9/8 for the **two-sided** objective; Section 5 supplies the geometric gadget adapted here. Ma–Wang–Zhang, J. Comb. Optim. 3, 213–225 (1999), DOI 10.1023/A:1009837726913, Section 3, explicitly reports prior NP-completeness of the one-sided problem (attributing it to Wu–Chao–Tang) and proves a 3-approximation in O(n²) time. We could not independently locate the exact original hardness argument in the cited 1998 conference paper; the present direct reduction establishes the one-sided conclusion regardless. We do not claim first resolution or novelty of the hardness conclusion.

Earlier repository notes (research/notes/GENE_TREE_ESTIMATION_ROUND2.md, PR #26) parked this row because naive subtraction of a common pendant shift from a two-sided fit can create negative edges. The direct construction below avoids that issue. It is not the bounded-rate question farach1995.2.

## 2. Explicit reduction

Start with a 3-CNF formula on n >= 2 variables, with three distinct variable indices per clause (the usual NP-complete restricted 3-SAT). A literal is (i,b), satisfied when assignment a(i)=b. Write C(j,k) for slot k in clause j.

Create labels v, h_i, L_(i,b), and c_(j,k), k=0,1,2. For a literal l, say it is *involved* in c_(j,k) if it occurs in one of the other two slots of clause j. For distinct labels set D=B+1, with the symmetric table B below; set D(x,x)=0.

| unordered label types | B |
|---|---:|
| v, L | 700 |
| v, h or c | 0 |
| h_i, h_j | 200 |
| h_i, L_(i,b) | 600 |
| h_i, L_(j,b), i≠j | 1000 |
| distinct literals, same variable | 2000 |
| literals, different variables | 1800 |
| h, c | 0 |
| L, c, involved | 700 |
| L, c, not involved | 900 |
| distinct c, same clause | 200 |
| c, different clauses | 0 |

All entries are integers between 1 and 2001 off the diagonal. The construction has 1+3n+3m labels and can be computed in quadratic time in that number.

**Theorem (gap equivalence).** For every such formula, satisfiability is equivalent to existence of a tree-like fit with budget 400, and is also equivalent to existence of one with budget 402.

### 2.1. Completeness

Given a satisfying assignment, construct a star of rays, one distinct ray for each literal. Put v at the origin. The true literal of a variable is at depth 900 on its own ray, the false literal at depth 1100 on its own ray, and h_i at depth 100 on the false-literal ray of i.

For each clause choose a satisfying slot s. Put c_(j,s) at the origin. For each k≠s put c_(j,k) at depth 200 on the ray of the literal in the unique third slot t≠s,k.

For two labelled points at depths p,q on the same ray their distance is |p-q|; on different rays it is p+q. Denote this unpadded tree distance by u. The following case check proves B≤u≤B+400 for distinct labels.

* v–literal: 900 or 1100; v–hub: 100; v–clause: 0 or 200.
* Distinct hubs: 200. A hub and either literal of its own variable have distance 1000. For a different variable the distance is 1000 or 1200.
* Opposite literals of the same variable: 2000. Different variables: 1800, 2000 or 2200.
* Hub–clause: one point has depth 100, the other depth 0 or 200, so distance is 100 or 300.
* For an involved literal and a clause point at the origin the distance is 900 or 1100. For a clause point at depth 200, the involved literal is either the one on its ray (distance 700 or 900) or the selected true literal on another ray (distance 1100). Distinct variable indices ensure distinct literal rays.
* A non-involved literal cannot be on the ray of a positive-depth clause point. Its distance is 900 or 1100 at the origin and 1100 or 1300 otherwise.
* Within a clause the three clause points are at the origin and on two distinct rays at depth 200; distances are 200 or 400. Across clauses any distance is in [0,400].

Finally, append a fresh pendant edge of length 1/2 to every label, moving that label to its endpoint. Each off-diagonal distance increases by exactly 1; the diagonal stays zero. Thus D≤d≤D+400, with distinct leaves and nonnegative edges. This proves completeness even when the unpadded positions of labels coincide.

### 2.2. Soundness

Suppose a tree-like distance d fits D with budget 402. The constraints needed below follow immediately from the table, dropping the extra 1 on lower bounds:
```
d(L_i0,L_i1) >= 2000
d(h_i,L_ib) <= 1003
d(v,L_ib) <= 1103
d(h_i,h_j) >= 200  (i≠j)
d(c_jk,L) <= 1103  (L involved)
d(c_jk,c_jt) >= 200  (k≠t)
```
The four-point condition is used in the form: for any w,x,y,z, d(w,x)+d(y,z) is at most one of d(w,y)+d(x,z) and d(w,z)+d(x,y).

Apply it to (v,h_i,L_i0,L_i1). The right-hand sums are at most 2106, hence d(v,h_i)≤106. Since n≥2, choose another hub and apply the triangle inequality to get d(v,h_i)≥94. Applying the same four-point inequality again, at least one literal f_i of variable i satisfies d(v,f_i)≥94+2000-1003=1091. Declare that literal false and its opposite true (choose either in case of a tie).

For different variables i,j apply four-point to (f_i,v,h_i,h_j). The left-hand sum is at least 1291. The alternative d(f_i,h_i)+d(v,h_j) is at most 1109, so the other alternative implies d(f_i,h_j)≥1291-106=1185. Similarly d(f_j,h_i)≥1185. Next use four-point on (f_i,h_j,f_j,h_i): the left-hand sum is at least 2370, whereas d(f_i,h_i)+d(h_j,f_j)≤2006. Hence d(f_i,f_j)+d(h_i,h_j)≥2370. By the triangle inequality d(h_i,h_j)≤212 and d(f_i,f_j)≤2206. In particular,
```
2158 <= d(f_i,f_j) <= 2206.
```

Suppose some clause has three false literals p,q,r. They are from distinct variables. Each of its three clause points is within 1103 of its two involved literals. Applying four-point to a clause point, its omitted literal, and its two involved literals shows that the distance to the omitted literal is at most 1103+2206-2158=1151. Consequently the two points c_(j,0), c_(j,1) are each within 1151 of every clause literal. Four-point on (c_(j,0),c_(j,1),p,q) gives
```
d(c_(j,0),c_(j,1)) <= 2*1151-2158 = 144,
```
contradicting the required lower bound 200. Every clause therefore has a true literal. Soundness uses only the triangle and four-point conditions, not an inverse pendant shift. Together with monotonicity of feasibility in the budget this proves both equivalences.

## 3. Complexity consequences

The gap theorem gives NP-hardness for the fixed decision budget 400, and separately 402. Membership in NP follows by guessing a binary unrooted topology and solving its rational linear feasibility system in nonnegative edge weights, with lower and upper path-sum inequalities; standard rational LP feasibility has polynomial-size certificates. The optimum is attained since each topology has a closed feasible polyhedron and the finite family of topologies contains a feasible star. Thus no polynomial-time exact algorithm exists unless P=NP. Moreover an approximation ratio at most 201/200 would produce cost at most 402 on satisfiable instances and cannot do so on unsatisfiable ones. This establishes the gap hardness for positive-off-diagonal, bounded-integer dissimilarities. We do not assert the same lower bound for inputs that themselves satisfy triangle inequalities, nor optimality of the known factor 3.

## 4. Formalization and limitations

The Lean target is the gap equivalence, universally quantified over clauses with injective variable indices per clause. The distance axioms explicitly encode the four-point characterization. The reduction and all bounds are included in the manuscript; the draft Lean proof uses the same ray placement and four-point inequalities. The polynomial-time encoding, standard 3-SAT hardness, rational LP certificate and classical characterization of tree metrics are external standard mathematical facts rather than a mechanization of complexity theory. No Lean kernel check or Palomar comparator run is claimed. The original mathematical question is answered; the repository status is Claimed, not a claim of first publication.

## References

1. M. Farach, S. Kannan, T. Warnow. A robust model for finding optimal evolutionary trees. Algorithmica 13 (1995), 155–179. https://doi.org/10.1007/BF01188585
2. R. Agarwala, V. Bafna, M. Farach, M. Paterson, M. Thorup. On the approximability of numerical taxonomy (fitting distances by tree metrics). SIAM J. Comput. 28 (1998), 1073–1085. https://doi.org/10.1137/S0097539795296334 ; full report https://www.dcs.warwick.ac.uk/reports/cs-rr-330.pdf
3. B. Ma, L. Wang, L. Zhang. Fitting distances by tree metrics with increment error. J. Comb. Optim. 3 (1999), 213–225. https://doi.org/10.1023/A:1009837726913
4. B. Y. Wu, K.-M. Chao, C. Y. Tang. Approximation and exact algorithms for constructing minimum ultrametric trees from distance matrices. COCOON 1998, 299–308. https://doi.org/10.1007/3-540-68535-9_34 (as cited by [3]; original increment-hardness attribution not independently verified).
5. P. Buneman. The recovery of trees from measures of dissimilarity. In Mathematics in the Archaeological and Historical Sciences (1971), 387–395.
