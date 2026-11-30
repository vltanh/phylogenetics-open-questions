# Nonnegative ordinary least squares: existence versus rejection of tree topologies

**Research draft — 30 November 2026.** Catalogue question cavallisforza1967.12.

## Abstract

Cavalli-Sforza and Edwards (1967, p. 564) asked whether changing the topology can always eliminate negative unconstrained ordinary least-squares (OLS) branch estimates. We answer no for general dissimilarities, including squared Euclidean dissimilarities on arbitrarily many taxa, but prove yes for every finite metric. More strongly, minimizing squared residuals over trees with nonnegative internal edges and free pendant edges yields a solution that is unconstrained OLS on every binary refinement of its contracted tree. For metric observations all its pendant estimates are nonnegative. Thus the globally optimal nonnegative fit is attainable by searching only unconstrained fits with no negative lengths. This does not imply that the unrestricted global OLS optimum is nonnegative or that an efficient topology search exists.

## 1. Problem and notation

Let X be a finite leaf set of size n ≥ 3. A topology is an unrooted binary phylogenetic tree with no degree-two vertices. Write c_S(i,j) for the zero-one cut indicator of an edge split S | X\\S. The fit is f(i,j) = p_i + p_j + sum_e w_e c_e(i,j) for i ≠ j, with f(i,i)=0, where p denotes pendant lengths and w internal lengths. Signed lengths are allowed in OLS. Let Q(d,f)=sum_{i<j}(d_ij-f_ij)^2. The Lean model sums over ordered pairs, exactly twice Q (diagonal terms are zero). It allows arbitrary internal split columns for the negative result; all tree topologies are included.

## 2. Unrestricted dissimilarities: complete negative answer

**Theorem 1.** Fix any leaf o and define d(o,i)=1 for every i≠o, d(i,j)=3 for distinct i,j≠o, with diagonal zero. For every topology the minimum unconstrained Q is zero and every unconstrained minimizer has a negative branch.

**Proof.** Assign pendant p_o=-1/2 and every other pendant 3/2, with all internal lengths zero. This exactly realizes d on every topology (Lean: star_exact). Hence a minimizer has Q=0 and agrees entrywise with d, since Q is a sum of nonnegative squares. Nonnegative cut lengths produce a pseudometric: each cut indicator satisfies the triangle inequality, and nonnegative sums preserve it (Lean: nonnegative_fit_triangle, including pendant contributions). But d(a,b)=3>2=d(a,o)+d(o,b) for any two other leaves a,b. Therefore no minimizer can have all lengths nonnegative (Lean: no_nonnegative_ols). The example works for any number of taxa, not just three.

**Squared Euclidean strengthening.** With m=n-1≥2, choose a regular simplex of m vertices of norm 1 centered at o=0. Its squared intervertex distance is 2m/(m-1)>2. Signed pendant lengths -1/(m-1) at o and m/(m-1) elsewhere, with zero internal lengths, realize those squared distances on every topology. The same triangle argument excludes nonnegative fits. The special example in Theorem 1 is itself squared Euclidean for n=3 (e.g. unit vectors at angle 120 degrees) or n=4 (equilateral unit vectors); for arbitrary n the simplex construction gives the stated squared Euclidean family. The geometric simplex construction is paper-only.

## 3. Metric inputs: existence and global nonnegative optimum

**Theorem 2.** Let d be a symmetric nonnegative dissimilarity satisfying the triangle inequalities. For every n≥3, at least one binary topology has an unconstrained OLS solution with all branch lengths nonnegative. In fact the best nonnegative OLS value over all topologies equals the minimum over unconstrained topology fits whose branch lengths are nonnegative.

**Proof.** First minimize Q over the finitely many binary topologies with internal lengths constrained to be nonnegative but pendant lengths free. Such a minimum exists. For a fixed tree, its design matrix has full column rank: a pendant length is recovered from half the sum of the distances from its leaf to two leaves in the other incident components minus their distance; an internal length is recovered by half an appropriate four-leaf contrast, using one leaf from each of its four incident components. These identities hold even for signed lengths. Thus the objective is coercive in the finite-dimensional weight vector, and the closed feasible set has a minimum. Minimize over the finite set of topologies.

Take a global minimizer and contract its zero internal edges. Retain all pendant edges, including those of zero or negative length. Let r=d-f. For a retained split S define g(S)=sum_{i in S,j outside S} r_ij. Varying a positive internal edge or any free pendant in both directions shows g(S)=0: for its cut vector c the change in Q along t is t^2 sum c^2 - 2t g(S); if this is nonnegative for all small positive t then g(S)≤0, and the reverse direction gives ≥0. Equivalently one can extend the inequality for all t≥0 in an arbitrarily small interval and take t→0. The algebraic one-sided lemma in Lean assumes the polynomial is nonnegative for all t≥0; in the positive-internal case use the forward variation for one sign and the small reverse interval for the other, or apply the same algebra after rescaling to a direction bounded by the available length. The interval argument is elementary (for b>0 take 0<t<min(δ,2b/(|c|+1))). 

At a vertex of degree m≥4 in the contracted tree, its incident components partition X into nonempty blocks A_1,...,A_m. Define R_ij=sum_{a in A_i,b in A_j}r_ab for i≠j and R_ii=0. The retained incident split normal equations give sum_j R_ij=0 for every i. A new split with side A_i∪A_j is a valid refinement and can be given any nonnegative length, keeping all other fitted distances fixed. Its first-order derivative requires
g(A_i∪A_j)=sum_k R_ik + sum_k R_jk - 2R_ij≤0.
Here R is symmetric. Consequently every off-diagonal R_ij≥0; zero row sums force every R_ij=0 (Lean: zero_blocks). Every newly inserted split in any binary refinement at this vertex is a union of blocks, so its g is zero. The same argument applies independently at every multifurcation.

Refine all multifurcations arbitrarily, inserting zero-length edges. All split normal equations now hold on the resulting binary topology. They are sufficient for an unconstrained OLS minimum: if v is any change of fitted distance arising from varying edge lengths, sum r_ij v_ij=0 by linearity, so
Q(d,f+v)=Q(d,f)+sum v_ij^2≥Q(d,f)
(Lean: stationarity_sufficient). Every internal branch of this unconstrained optimum is nonnegative.

It remains to show that pendants are nonnegative for metric d. At a pendant i in a binary tree, the other two incident components have leaf sets A and B, of sizes a,b>0. Let x=sum_{u∈A}r_iu, y=sum_{v∈B}r_iv, z=sum_{u∈A,v∈B}r_uv. Normal equations at the three incident edges give x+y=x+z=y+z=0, hence x=y=z=0. For u∈A,v∈B the fitted signed tree distances obey f_iu+f_iv-f_uv=2p_i. Summing observed triangle inequalities gives
0≤2ab p_i + b x + a y - z = 2ab p_i.
Thus p_i≥0 (Lean: pendant_nonnegative). The selected internal-only global minimizer is now feasible for the fully nonnegative problem, so it is also globally optimal there. Conversely the fully nonnegative feasible region is contained in the internal-only region. This proves both assertions. In fact any fully nonnegative global minimizer is also an internal-only global minimizer and has the same refinement property. ∎

**Algorithmic corollary.** Enumerate binary topologies, calculate ordinary unconstrained LS using their full-rank design matrices, reject negative-length solutions, and return the surviving fit of smallest residual. Under metric input, at least one survives, and this is an exact global nonnegative LS algorithm. It is exponential in n (there are (2n-5)!! labeled binary topologies), not a new polynomial-time algorithm. For a fixed topology the normal equations and residual are a certificate. No optimality over other topologies is implied by a local NNI optimum.

## 4. Prior work and novelty limits

- Cavalli-Sforza and Edwards, *Phylogenetic analysis: models and estimation procedures*, Evolution 21 (1967), 550–570, p. 564, https://doi.org/10.1111/j.1558-5646.1967.tb03411.x. Original question and unrestricted least-squares formula.
- Felsenstein, *An alternating least squares approach to inferring phylogenies from pairwise distances*, Systematic Biology 46 (1997), 101–111, https://doi.org/10.1093/sysbio/46.1.101. Constrained iterative fitting and negative-length handling.
- Hosseini et al., *Semi-labeled unrooted binary tree optimization subject to nonnegativity*, Networks (2022), https://doi.org/10.1002/net.22090, Section 2.3 and Lemma 1. Already proves nonnegative leaf edges under triangle inequality and that a negative internal OLS edge has a positive NNI alternative. The pendant calculation here is a short residual proof of the published result. The global contraction-and-refinement argument is distinct from the local NNI statement. No direct prior proof of the global existence/equivalence theorem was located in the searches performed; priority is not established.
- *Estimating Phylogenies from Molecular Data* (2011), https://pmc.ncbi.nlm.nih.gov/articles/PMC7120563/. Reviews constrained and unconstrained fits and the special additive/ultrametric cases.

Repository audit: catalogue row was open with no known answer, draft, or work entry; the question-path map had no matching question; exact-ID searches of code and all PR states returned no matches. Search terms included the original title and negative branches, OLS metric nonnegative branch existence, NNI and metric triangle inequality. The standard handling of negatives is well known; no novelty claim is made for the elementary counterexample or pendant result.

## 5. Formalization and limits

The draft Lean code proves Theorem 1 in the explicit cut-vector model for arbitrary internal splits, with no tree-dependent assumptions. For Theorem 2, its algebraic lemmas (one_sided_stationary, zero_blocks, pendant_nonnegative, stationarity_sufficient) match the algebra in the proof. The finite-topology existence, tree refinement geometry, summation of normal equations and bounded-interval derivative bridge have mathematical proofs above but are not yet encoded as one end-to-end Lean theorem. The simplex realization and algorithmic corollary are also not formalized. The Palomar challenge and solution have identical declarations; challenge has deliberate sorry placeholders, solution has no written sorry. Neither compilation nor Comparator nor registry submission has been performed. Claimed denotes mathematical resolution only; this is not a kernel-verified complete formalization or an independently reviewed publication.

