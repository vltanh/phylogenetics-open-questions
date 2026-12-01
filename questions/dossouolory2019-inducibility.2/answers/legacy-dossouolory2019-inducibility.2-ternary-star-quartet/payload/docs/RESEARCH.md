# Q4 continuation checkpoint

Question: dossouolory2019-inducibility.2.
Audit date: 2026-11-29 America/Chicago (2026-11-30 UTC).
Status: Claimed exact result. The quartic certificate, constructive centroid, finite equality characterization and density limits are now in the accompanying source-reviewed, uncompiled Lean draft. Do not confuse with previously completed .8 four-leaf branching package.

## Novelty audit

- Catalog row 5017 asks exact I3(Q4), where Q4 has root branches S3 and a leaf.
- Existing main package dossouolory2019-inducibility.1-five-leaf-inducibility has been read:
  README and complete paper.tex. Its Q symbol is the balanced binary quartet,
  and its results concern binary A5. It contains no ternary Q4 argument.
  https://github.com/vltanh/phylogenetics-open-questions/tree/main/drafts/dossouolory2019-inducibility.1-five-leaf-inducibility
- Main A5 commit searches return 323be45720ffa955debdd57c3daea8891eb5b0fe
  (spine reduction) and 7a8ca979a3b0f2199c048ce399db6cb96c1513cf
  (certified seven decimals). Their scope is A5.
- Fresh PR searches Q4 and quoted Q_4 returned none; the catalogue-ID/broad
  inducibility query returned this session's .8 PR #294, a different shape.
- Fresh commit searches Q4 and ternary returned none.
- Branch-name searches q4, ternary and inducib returned none.
- COMBINATORICS_ROUND2.md at d74f23db7af09d94a9069fe45a4b76492c777604 was
  reread: its earlier unsuccessful inducibility attempt is the finite even
  binary tree question, not Q4.
- Prior inventory from this session covered main, 307 branches and 285 PRs,
  with a subsequent root-agent refresh of 100 newest PRs through #332.
  No earlier Q4 attempt was found. This is bounded evidence, not a priority guarantee.

## Primary literature

1. Dossou-Olory and Wagner, On the inducibility of small trees, DMTCS 21(4)
   (2019), DOI https://doi.org/10.23638/DMTCS-21-4-13.
   Publisher: https://dmtcs.episciences.org/articles/5804
   Full paper: https://dmtcs.episciences.org/en/articles/5381/download
   Theorem 2: 59/416 <= I3(Q4) <= 73848853/514606225.
   Section 5 gives exact coupled S3/Q4 recurrences and the 1:3 pair of complete
   ternary branches attaining the lower bound asymptotically.
   Conclusion Question 1 asks exact value and suggests lower-bound optimality.
2. Dossou-Olory and Wagner, Further results on the inducibility of d-ary trees,
   Australasian J Combinatorics 81(1) (2021), 1-24.
   Full author version https://arxiv.org/pdf/1811.11235
   Publisher https://ajc.maths.uq.edu.au/pdf/81/ajc_v81_p001.pdf
   Even/balanced matching-degree cases and convergence results, not an exact
   Q4 value located.
3. Brosch and Puges, Getting to the root of the problem: sums of squares for
   limits of trees, Mathematical Programming 218 (2026), 505-561; online 2025.
   https://doi.org/10.1007/s10107-025-02305-1
   Full text https://link.springer.com/article/10.1007/s10107-025-02305-1
   Its host model is rooted binary trees; it cites ternary bounds from the
   2019 paper but does not solve the ternary Q4 problem.
4. Coronado, Mir, Rossello and Valiente, A balance index for phylogenetic trees
   based on rooted quartets, J Math Biol79 (2019),1105-1148.
   https://doi.org/10.1007/s00285-019-01377-w
   Extremal results concern a weighted rooted-quartet balance index on all
   trees or binary trees, not the individual bounded-degree Q4 objective.
   Publisher abstract inspected; arXiv PDF and author-copy fetch failed.
5. Sand et al., Algorithms for Computing the Triplet and Quartet Distances for
   Binary and General Trees, Biology2 (2013),1189-1209.
   https://doi.org/10.3390/biology2041189
   General rooted/unrooted quartet counting is prior background. It does not
   give the degree-four host extremal theorem.
6. A recent author-paper search located arXiv:2604.11813, on nearly independent
   vertex subsets and the Merrifield-Simmons index; checked and unrelated.
7. Chan, Kral', Mohar and Wood, Inducibility and universality for trees,
   Combinatorial Theory 2(3) (2022), article 2.
   https://doi.org/10.5070/C62359150
   Full text https://arxiv.org/pdf/2102.02010
   The introduction (page 2) defines densities among k-vertex connected
   subtrees and explicitly distinguishes its definition from leaf-induced
   topological-tree inducibility. This cited-by paper therefore does not
   answer the present Q4 question.

Searches used both engines, with primary-source checking, for exact Q4 names,
59/416, ternary inducibility, maximum unresolved quartets, star quartets,
bounded/maximum degree four, and recent author work. No later exact Q4 theorem
or degree-four unresolved-quartet maximum was located.

## Exact counting

Let n(T), s(T), q(T) count leaves, induced S3 and induced Q4.
For branches T_i of sizes n_i and total n:
s(T) = sum s(T_i) + n1*n2*n3 at a ternary node; no cross term at a binary node.
q(T) = sum [q(T_i)+(n-n_i)s(T_i)] for either root arity.

Globally, each ternary node v contributes
  (N-x_v) a_v b_v c_v
to q(T), where x_v is its descendant leaf count and a_v,b_v,c_v are child counts.
This counts one leaf in each of its three child components and one outside.

After suppressing a binary root, this is exactly the number of unresolved
unrooted quartets: sum of four-component products over degree-four vertices.
Thus Q4 is invariant under edge rerooting. Root arity three becomes an
unrooted degree-three vertex, which contributes no unresolved quartet.

## Balanced branch domination

For fixed total N define
  B_N(x)=N*x^3/24 - x^4/26.

For a subtree of n leaves define its global contribution
  F_N(T)=q(T)+(N-n)s(T).

Claim, proved by induction below:
  F_N(T) <= B_N(n)-n*B_N(1) whenever 16n<=13N.
This is a finite inequality. The leaf correction is essential for sharp
finite equality; leaves have F=0 and B_N(1)-B_N(1)=0.

For a binary split a+b=x, the gain relative to B_N(x) is
  G2 = ab/104 * (x(16x-13N)-8ab) <=0 under 16x<=13N.

For a ternary split a+b+c=x, put e2=ab+bc+ca and e3=abc.
The gain is
  G3 = [e2*x*(16x-13N)-8e2^2+e3*(117N-120x)]/104
     = -[(13N-16x)(x*e2-9e3)+8(e2^2-3x*e3)]/104 <=0.

The two nonnegative factors follow from
  x*e2-9e3 = a(b-c)^2+b(c-a)^2+c(a-b)^2
and
  e2^2-3x*e3 = ((ab-bc)^2+(bc-ca)^2+(ca-ab)^2)/2.

Thus induction follows with actual positive integer leaf counts and no limit argument.
Complete balanced ternary branches attain equality whenever their size is 3^h.

## Constructive centroid bridge for the formal model

Use recursive actual trees:
  Tree.leaf | Tree.fork(a,b) | Tree.triple(a,b,c).
Use Centre2, Centre3, Centre4 holding two, three, four actual branch trees.

For centre branch sizes n_i,total N define
  Score(C)=sum_i[q_i+(N-n_i)s_i] + product_i n_i if arity4.
For arity2/3 there is no product term.
Centre2/3 are exactly the original root recurrence.
Centre4 score equals q(fork(a,triple(b,c,d))) by direct expansion.

If a branch t has n(t)>N/2, it is not a leaf for N>=2.
Move the centre into t:
- combine the other r-1 branches into an up-tree (identity, fork or triple);
- replace t by its two or three children and append that up-tree.
The new centre has arity3 or4.
Direct s/q recurrence algebra proves equal N and equal Score.
Every new branch is strictly smaller than n(t): child sizes are proper
and the up-tree has N-n(t)<N/2<n(t).
The old heavy branch was the largest. Strong induction on largest branch
size therefore yields a centre with every branch size <=N/2.
This is a proof from actual trees, not a centroid assumption.

## Closed centroid quartic

At the centroid every branch has n_i<=N/2<13N/16, so apply branch domination.
For fewer than four branches pad with zero masses. It remains to prove
  sum_i [N a_i^3/24-a_i^4/26]+a1*a2*a3*a4 <= 59N^4/9984
for sum a_i=N, a_i>=0, 2a_i<=N.

Equivalently at N=1:
  13 sum a_i^3 -12 sum a_i^4 +312 a1*a2*a3*a4 <=59/32.
Numerical optimizations on the capped simplex find the unique maximum
at a_i=1/4. The root agent independently supplied a homogeneous nonnegative certificate, reproduced below and proved in lean/QFour/Quartic.lean.

The resulting complete finite conclusion is
  q(T) <= 59N^4/9984 - N^2/24 + N/26.
Equality is attained when N=4*3^h by an unrooted degree-four centre
with four complete ternary branches. Its rooted representative is
fork(C_h,triple(C_h,C_h,C_h)), exactly the source's 1:3 construction.
Hence I3(Q4)=59/416.

## Discarded route

The simple Bellman potential
  U_N(x)=B_N(x)+x^2(16x-13N)_+^2/3328
fails at nonroot masses, e.g. x about0.9093 with branches
0.08137,0.74657,0.08137 for N=1. The centroid proof bypasses this false
global potential. Do not use that potential as a theorem.


## Completed certificate and equality

With x=a+b-c-d, y=a+c-b-d, z=a+d-b-c, the centroid domain implies
|x|+|y|+|z|<=N. Multiplying the quartic deficit by 9984 gives
D=36N^2 sum(x^2)-324Nxyz-33sum(x^4)+114sum(x^2 y^2).
Replacing x,y,z by absolute values does not increase D. For nonnegative
x,y,z, let t=x+y+z, s=sum(x^2), q=xy+xz+yz, r=xyz. Then
D=36N(N-t)s+36(N-t)(ts-9r)+3t^4+60t(tq-9r)+48(q^2-3tr).
Every term other than 3t^4 is nonnegative by elementary weighted-square
identities. Thus D>=3t^4, with equality in the original bound exactly
at a=b=c=d=N/4. These identities were independently checked symbolically.

At a balanced centre, each branch deficit is nonnegative. A binary split
has strictly positive deficit; a ternary split has zero deficit exactly
when its three masses agree and all child deficits vanish. Induction
therefore gives complete ternary branches, all of the same height. This
proves the finite equality characterization, not merely the limit constant.

The paper states the literal recursive centre-move endpoint matched by
Lean. Its ordinary graph-isomorphism interpretation is explained in prose;
no independent graph quotient API has been formalized.
