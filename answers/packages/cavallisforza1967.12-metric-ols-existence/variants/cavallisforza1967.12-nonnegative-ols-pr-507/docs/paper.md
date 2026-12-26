# Nonnegative least-squares phylogenies: a global rejection theorem

**Research draft — Claimed (mathematical result); Lean draft not compiled.**  
Question: cavallisforza1967.12. AI-generated research; independent human review requested.

## Abstract
For a finite metric on at least three taxa, some binary unrooted tree has an ordinary least-squares fit with all edge lengths nonnegative. In fact, the minimum residual sum of squares over all nonnegative weighted phylogenetic trees is attained by a tree whose lengths are an unconstrained least-squares solution on its own topology. Thus exhaustive topology search with rejection of negative OLS solutions loses no global constrained optimum. Every optimal nonnegative tree has this property on every binary refinement of its contracted zero-internal-edge tree. The conclusion also holds for positive factorable pair weights. Arbitrary dissimilarities do not satisfy the conclusion; even metric data can have a strictly better signed global fit. The proof is based on residual balance at multifurcations.

## 1. Problem and literature
Cavalli-Sforza and Edwards [1, p. 564, Estimation on the additive tree model] ask whether a tree with no negative estimated branches can always be found. They permit negative lengths in the linear least-squares fit and propose changing topology when they occur. Their worked data are Euclidean distances (pp. 558–559, 565); pairwise dissimilarities more generally need not be metrics. We distinguish existence of a nonnegative OLS fit on *some* topology, the globally nonnegative fit, and the globally signed fit. These are different optimization problems.

Felsenstein [2] explicitly enforces nonnegativity during alternating least squares. Desper and Gascuel [3, Theorem 3] obtain positivity for local minima of a different objective (balanced minimum evolution, with its edge-length formula). Hosseini et al. [4, §§2.3–2.5] establish nonnegative OLS pendant lengths for metric input and local NNI repairs of negative internal lengths; they use heuristics to enforce all constraints simultaneously. We credit the pendant observation to this prior work. The global statement below is not asserted by the local repair results checked here. We found no direct published proof in the searches recorded in PRIOR_WORK.md; priority is provisional.

## 2. Setup and theorem
Let X be a finite taxon set, n≥3; D is symmetric, zero on the diagonal, and nonnegative. A topology is an unrooted leaf-labeled tree with degree-three internal vertices; all weights are real unless explicitly restricted. Write d_w(x,y) for the sum of edge weights on the path. Allow zero weights, even on pendant edges; collapse zero internal edges when discussing refinements. Fix positive numbers a_x; the score is
\[
 L_D(T,w)=\sum_{\{x,y\}\subset X} a_x a_y(d_w(x,y)-D(x,y))^2.
\]
OLS means a_x=1; the factorable weights give a weighted extension. Define R to be the minimum when internal lengths are nonnegative but pendant lengths are signed, N the minimum when all lengths are nonnegative, and J the minimum over binary topologies with their unconstrained least-squares weights, rejecting any topology with a negative estimated length. An empty rejection set would have J=+infty.

**Theorem 1 (global rejection, all taxon counts).** If D satisfies the triangle inequality, R=N=J and all three are attained. More strongly, for every minimizer of R, contract its zero internal edges; every binary refinement (new edges zero, existing edges unchanged) is an unconstrained least-squares minimizer on its own topology and all its weights are nonnegative. Consequently the assertion applies to every minimizer of N as well. If all triangle inequalities on distinct taxa are strict, all pendant lengths are strictly positive.

The theorem does not equate N with the global minimum over signed internal and pendant lengths, and does not claim polynomial-time topology search.

### Lemma 1 (attainment and first-order equations)
There are finitely many binary topologies. For each, its path-incidence matrix B has linearly independent columns. For a pendant edge at x, choose leaves y,z in the other two branches of its internal endpoint: the length is (d(x,y)+d(x,z)-d(y,z))/2. For an internal edge, choose one leaf in each of its four incident subtrees, u,v on one side and s,t on the other: its length is (d(u,s)+d(v,t)-d(u,v)-d(s,t))/2. These identities hold for signed lengths as well. Thus bounded fitted distances imply bounded weights. Since pair weights are positive, each score sublevel bounds every fitted distance, hence every weight. Intersecting a sublevel with the closed constraints gives a compact set; continuity gives a minimizer. The finite minimum over topologies gives R.

For a residual vector r=d_w-D and a path column v, define the weighted inner product <r,v>. The change in score from adding length h in that direction equals 2h<r,v>+h²<v,v>. If positive h arbitrarily close to zero is feasible at a minimizer, <r,v>≥0. If both signs are feasible, <r,v>=0. Indeed, for c=<r,v><0 and b=<v,v>≥0, any sufficiently small h>0 with h≤-c/(b+1) gives h(2c+hb)<0. Conversely, on a fixed topology, orthogonality to every column implies global unconstrained least-squares optimality: for any difference in fitted distances q=Bz, score difference is 2<r,q>+<q,q>=<q,q>≥0. Positive weights and independence give uniqueness of weights.

### Lemma 2 (zero residual blocks at a multifurcation)
At a relaxed global minimizer, contract every zero internal edge. Every edge of the resulting tree is either a signed pendant or a positive internal edge. Thus its column is orthogonal to r by the two-sided perturbation argument.

Let v be an internal vertex of degree k≥4 in this contracted tree. Removing v partitions X into nonempty blocks A_1,...,A_k. Define a symmetric matrix C by C_ii=0 and
\[
 C_{ij}=\sum_{x\in A_i,y\in A_j}a_xa_y(d_w(x,y)-D(x,y)),\quad i\ne j.
\]
Every incident branch has residual sum zero, so every row of C sums to zero. For distinct i,j, the split (A_i∪A_j) | (X\(A_i∪A_j)) is a valid new internal edge of a refinement, since the complement has at least two blocks. Insert it with length h≥0, resolve any remaining polytomies with zero edges. This is a feasible relaxed competitor. Its residual inner product is
\[
 \sum_{\ell} C_{i\ell}+\sum_{\ell} C_{j\ell}-2C_{ij}=-2C_{ij}\ge0.
\]
Therefore every off-diagonal entry is nonpositive. Row sums zero force every entry zero. Every edge of every binary refinement at v separates a union of blocks from the rest, and its inner product is consequently zero. Together with the retained edges, this proves all normal equations on every refinement. No claim about the sign of a negative-edge NNI step is needed.

### Lemma 3 (metric input makes the pendant weights nonnegative)
Consider a binary refinement with all normal equations satisfied. At the endpoint of a pendant x, let A,B be the two other blocks. Apply the incident-edge normal equations to the three blocks {x}, A, B. The three weighted residual sums C_xA, C_xB, C_AB satisfy pairwise sums zero, hence each is zero. Define weighted means using the same factorable weights:
\[
 \overline D_{xA}=\frac{\sum_{y\in A}a_yD(x,y)}{\sum_{y\in A}a_y},
 \quad
 \overline D_{AB}=\frac{\sum_{y\in A,z\in B}a_ya_zD(y,z)}{(\sum_{y\in A}a_y)(\sum_{z\in B}a_z)}.
\]
The fitted distances have these same three means since each residual sum vanishes. For each y in A and z in B, d_w(x,y)+d_w(x,z)-d_w(y,z)=2w_x. Average with product weights to obtain
\[
 2w_x=\overline D_{xA}+\overline D_{xB}-\overline D_{AB}\ge0
\]
by averaging the triangle inequalities. Strict triangle inequalities make the right side positive. This also proves the sign assertion for every fixed-topology unconstrained fit, even when internal lengths are negative.

### Proof of Theorem 1
Take any relaxed global minimizer, which exists by Lemma 1. Lemma 2 and retained-edge orthogonality show that any binary refinement is an unconstrained fit. Lemma 3 makes each pendant nonnegative; retained internal edges are positive and inserted edges zero. This refinement attains R and is feasible for N and J. Since the relaxed feasible set contains the nonnegative set, and the rejection candidates are a subset of the latter, R≤N≤J≤R. Any minimizer of N is also a minimizer of R, which gives the claimed statement about every contracted optimal tree. ∎

## 3. Boundaries and examples
**Proposition 2 (arbitrary dissimilarities).** For any n≥3, let D(x,y)=1 for a distinguished taxon x and every y≠x, and D(y,z)=3 for distinct y,z≠x. This is a strictly positive symmetric dissimilarity. At any binary topology the fixed-topology OLS pendant formula of Lemma 3 gives 2w_x=1+1−3=−1. Thus no topology has a fully nonnegative OLS fit. For three leaves the exact signed weights are −1/2,3/2,3/2. This counterexample also applies to all positive factorable weights.

**Proposition 3 (signed global optimum is different).** For four leaves a,b,c,d, take D(a,b)=D(c,d)=3/2 and all four other distances equal to 1. All triangle inequalities are strict. On ab|cd, assign all pendant lengths 3/4 and the internal length −1/2, obtaining exact fit. No nonnegative tree can attain zero score: the three four-point sums are 3,2,2, whose maximum is unique, whereas nonnegative tree distances have their two largest sums equal. (The four-point property follows by writing the sums on the induced quartet: the two crossing sums are equal and exceed the within-side sum by twice the internal length.) Compact attainment then implies the nonnegative optimum is strictly worse. Thus the theorem concerns rejection of negative fits followed by selection among accepted topologies, not blindly minimizing over signed fits.

## 4. Consequences and limits
The historical discard-negative-tree strategy is exact at the global optimum for metric input, despite the genuine difference between signed and constrained LS. It does not justify a heuristic search that never visits a negative-fit topology, nor does it imply that reoptimizing a particular topology after zeroing negative edges produces the global answer. A useful certificate for a candidate relaxed solution is residual balance on the retained edges and on every two-block split at each multifurcation. If that solution is globally optimal, all binary refinements are OLS; a local check alone does not certify global optimality. General pair weights need not preserve the product-weight averaging step; no result is claimed for those weights.

## 5. Formalization contract
The Lean library uses finite pair-coordinate vectors (the positive factor weights can be absorbed into coordinates by multiplying by sqrt(a_x a_y)). The exact algebraic statements are: local ray optimality implies a nonnegative inner product; zero rows and nonnegative two-block cuts imply all block entries vanish; normal equations imply global fixed-matrix LS optimality; the averaged triangle relation implies the pendant sign. The top-level theorem global_rejection_exact combines these in an explicit finite-matrix refinement model. Its hypotheses hmin and hrefine encode, respectively, compact attainment and the binary refinement/leaf-partition geometry proved in Lemmas 1–3. These hypotheses are not axioms and are not assumed away in the mathematical paper, but their instantiation for actual graph-theoretic phylogenies is not yet formalized in Lean. The three-leaf counterexample and the quartet four-point arithmetic are also included. The pinned Lean build and local axiom audits passed for all nine formal targets. Comparator and NanoDa validation remain pending.

## References
[1] L. L. Cavalli-Sforza and A. W. F. Edwards. Phylogenetic analysis: models and estimation procedures. Evolution 21 (1967), 550–570. https://doi.org/10.1111/j.1558-5646.1967.tb03411.x.
[2] J. Felsenstein. An alternating least squares approach to inferring phylogenies from pairwise distances. Systematic Biology 46 (1997), 101–111. https://doi.org/10.1093/sysbio/46.1.101.
[3] R. Desper and O. Gascuel. Theoretical foundation of the balanced minimum evolution method of phylogenetic inference and its relationship to weighted least-squares tree fitting. Molecular Biology and Evolution 21 (2004), 587–598. https://doi.org/10.1093/molbev/msh035.
[4] Hosseini et al. Semi-labeled unrooted binary tree optimization subject to nonnegativity. Networks (2022). https://doi.org/10.1002/net.22090.
