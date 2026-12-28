# Profile compression checkpoint

**Integration note:** the two-positive-profile specialization and zero-graft
structural bijections are now integrated into the parent package, with actual
Lean proof drafts, manuscript statements, and the table-free production sampler
in `checks/ppm_two_profiles.py`. The general fixed-profile-count generating
function development below remains a separately labelled, unformalized
checkpoint. Its original test record is retained.

Status of the general fixed-profile-count route: **mathematical derivation and
independently checked implementation, retained as an unformalized checkpoint**.
It is included in the archive for the research record, outside the manuscript's
theorem set and the Lean targets. The two-profile specialization has been
integrated as described above.
This is a continuation of `pradhan2018.2`, not a separate catalogue question.

## Result and scope

For the original noiseless PPM model, with a fixed observed root and **k distinct
nonzero frequency profiles**, exact counting and uniform sampling take
polynomial time in the number of mutations for every fixed k. Arbitrarily many
mutations may share each profile, and arbitrarily many all-zero profiles are
allowed. The number of samples is unrestricted. No label-dependent extra edge
or child-set constraints are assumed.

This is an XP result in k, not a claimed fixed-parameter tractability result.
The full catalogue question remains Partial. Generic labelled generating
functions and Prüfer codes are classical; novelty is only the proposed PPM
compression and its consequences, subject to further literature review.

## 1. Structure of an equality block

Remove zero-profile vertices temporarily. Suppose a parent and one child have
the same nonzero profile q. That child consumes exactly the parent's capacity
in every sample. Any other nonzero-profile child has a positive coordinate in
some sample and would violate the sum condition in that sample. Consequently:

1. Every positive vertex has at most one same-profile child.
2. If it has such a child, it has no other positive child.
3. Every positive child with a different profile is strictly below its parent's
   profile in coordinatewise order.

Thus equal-profile vertices within a subtree rooted at their profile form a
single directed chain. Indeed, a path which moves to a strictly lower profile
can never return to the former profile. All other positive descendants branch
from the final vertex of this chain. Different branches from a higher profile
can contain several separate chains of the same lower profile.

This last possibility is why simply collapsing equal columns does not preserve
the labelled solution space. For frequencies (1,1/2,1/2), root fixed at the first
vertex, there are three trees: two chains and the two-child star. Expanding one
collapsed lower-profile vertex only as a chain misses the star.

## 2. Triangular generating functions

Order distinct positive profiles q_1,...,q_k so that a profile strictly above
another appears earlier; decreasing sum of coordinates gives such an order.
Let m_i be their multiplicities, n_+=sum m_i, and

    P = product_i (m_i + 1).

Let T_i(x_1,...,x_k) be the multivariate exponential generating function for
labelled rooted positive-profile trees whose root has type i. The root's label
is among the labelled vertices counted by x_i. Define J_i as the types strictly
below i. For a child multiplicity vector c supported on J_i, call c admissible
when sum_j c_j q_j <= q_i coordinatewise. Then

\[
 T_i(x)=\frac{x_i}{1-x_i}\,F_i(x),\qquad
 F_i(x)=\sum_{c\text{ admissible}}\prod_{j\in J_i}\frac{T_j(x)^{c_j}}{c_j!}.
\]

All series are truncated at x_i^{m_i+1}. Every c_j can be bounded by m_j, so the
display is finite after truncation. The recurrence is triangular in i, hence
requires no fixed-point solution.

**Proof.** By the equality-block structure, a root-type-i tree consists of a
nonempty ordered chain of type-i vertices, followed at its last vertex by an
unordered collection of lower-profile rooted trees. A chain of l labelled
type-i vertices has l! orders, so its exponential coefficient is one and its
series is x_i/(1-x_i). For c_j children of type j, the ordered product T_j^{c_j}
counts all orders of the labelled child trees; division by c_j! removes the
ordering. Distinct child roots have distinct labels, so this action is free,
even when tree shapes or child sizes coincide. The local capacity depends only
on their root profiles, giving exactly the stated admissibility test. The
decomposition is unique once the order of children is forgotten. Conversely,
assembling these pieces satisfies every local sum condition and produces a tree.

If the designated root belongs to class a, the fixed-root positive-tree count is

\[
 K_+=(m_a-1)!\prod_{i\ne a}m_i!\,[x_1^{m_1}\cdots x_k^{m_k}]T_a(x).
\]

Indeed, multiplying the exponential coefficient by product m_i! counts all
labelled trees with an arbitrary root of type a; label symmetry makes the m_a
possible root labels equipotent.

### A direct polynomial bound

Sparse tables have at most P coefficients. A deliberately elementary
implementation uses quadratic polynomial multiplication. All needed powers
cost O(n_+ P²) rational operations. At most P admissible child-count vectors per
type, with at most k factors each, cost O(k² P³) operations in total. Forming the
chain factors costs O(n_+ P). Storing all per-child-vector products uses
O(k P²+n_+ P) rational cells. These bounds establish polynomial time and space
for fixed k; they are not asserted optimal.

Exponential generating coefficients have denominators dividing products of
factorials, and counts of labelled trees have O(n log n) bits. Intermediate
ordered-product multiplicities are bounded by polynomial powers of n raised to
O(n), so exact rational arithmetic has polynomial bit cost for fixed k, in
addition to the rational input-capacity comparisons. Input frequency numerator
and denominator lengths are included in that preprocessing cost.

The prototype pre-bounds c_j by

    min(m_j, min_{s:q_js>0} floor(q_is/q_js)),

which can be much smaller than m_j. It computes only powers that an earlier
profile can use. This affects practical work, not correctness or the broad bound.

## 3. Exact uniform generation without breaking profile symmetry

For a type-i subtree on a prescribed set of labels, all its type-i labels form
the initial chain. Fix its first label as the requested root and uniformly
permute the remaining type-i labels. Let R be the remaining multiplicity vector.

Choose the child-count vector c with weight

\[
 [x^R]\prod_j T_j^{c_j}/c_j!.
\]

For the chosen c, temporarily order the children of each type and consider the
ordered list of factors. Suffix products of those factors allow sequential
choice of a factor's multiplicity allocation u with weight

\[
 [x^u]T_j\;[x^{R-u}]\text{(remaining factor product)}.
\]

Choose a uniformly random subset of each type's currently available labels of
the chosen size. Choose the child's root uniformly among its allocated type-j
labels and recurse. Finally forget the temporary ordering of same-type children.
All draws use exact rational weights converted to integer tickets.

**Uniformity proof.** An allocation into component multiplicities u and R-u has
product_i binom(R_i,u_i) label partitions. The numbers of component structures
are their exponential coefficients multiplied by the corresponding factorials.
The binomial terms cancel those factorials, so the coefficient-product weights
are exactly the proportions of labelled completions. The same argument applies
at every suffix choice. Root-label symmetry and uniform chain permutations give
the correct conditional label distribution. An unordered collection with c_j
type-j children has exactly c_j! temporary orders; the division in the initial
choice compensates for precisely that multiplicity. Hence every labelled tree
with the fixed root has probability 1/K_+.

Using direct suffix multiplication at each recursive call costs at most
O(n_+² P²+k n_+ P) arithmetic operations per sample after preprocessing. This
coarse bound remains polynomial for fixed k and can be improved by caching.

## 4. Zero-profile vertices factor independently

Let q=n_+>0 and z be the number of zero-profile vertices. A zero vertex cannot
parent a positive vertex. Deleting all zero vertices therefore leaves one of
the positive-profile feasible trees. Conversely, zero vertices can be attached
as any directed forest whose roots are the q positive vertices: capacities are
unchanged. For z>0, the number of these forests is

\[
 q(q+z)^{z-1}.
\]

For z=0 the factor is one. Thus K=K_+ q(q+z)^{z-1} when z>0, independently of
the topology of the positive tree.

**Weighted Prüfer proof and sampler.** Contract the fixed positive tree to a
new sink *. A zero-to-positive parent edge becomes a zero-to-* edge with q
possible choices of its original positive endpoint. Thus an undirected tree
on the z zero vertices and * has q^{deg(*)} expansions. The Prüfer code has
length z-1. Give * weight q and each zero vertex weight one, and draw every
code entry independently proportionally to these weights. Weighted Prüfer
enumeration gives total weight q(q+z)^{z-1}. Decode the tree, orient it toward *,
and independently choose a uniform positive endpoint for every edge to *.
The expansion choices cancel q^{deg(*)}, making every actual grafting forest
equally likely. Graft it onto the independently uniform positive tree.

If q=0, all vertices are zero; every fixed-root labelled tree is feasible and
ordinary uniform Prüfer sampling applies, with N^{N-2} trees for N>=2 and one
tree for N=1. Heap-based decoding costs O(N log N); linear-time decoders are
also classical.

For an unspecified observed root, all eligible positive roots lie in the one
dominating profile class and are symmetric. Multiply a fixed-root count by
that class's multiplicity and choose its root uniformly. In the all-zero case,
multiply by N and choose any root uniformly.

## 5. Closed form for two positive profiles

Let a>=1 vertices have the dominating profile u, with the root fixed among them,
and b vertices have profile v != u, v positive and v<=u. Set

    d = min_{s:v_s>0} floor(u_s/v_s).

The a top vertices form one chain starting at the fixed root. The b lower
vertices form an unordered set of l nonempty ordered chains attached to its
end, for 1<=l<=min(b,d). Consequently, for b>0,

\[
 K_+=(a-1)!\sum_{\ell=1}^{\min(b,d)}
       \frac{b!}{\ell!}\binom{b-1}{\ell-1}.
\]

For b=0 the count is (a-1)!. The summands are the classical unsigned Lah numbers.
An elementary proof chooses a permutation of the b labels and l-1 cut positions;
each unordered chain collection occurs l! times by permuting its chains.

`TwoProfileInstance` implements the closed form directly and constructs no
multivariate tables. This yields an O(a+b)-operation combinatorial sampler once
the l weights
are available: choose l by those integer weights, choose a uniform permutation
and cut subset, and forget the order of the resulting chains. Zero profiles are
handled by the independent grafting sampler above.

## 6. Verification and research limits

Run `python3 verify_profiles.py` in this directory. The checked implementation:

- agrees with exhaustive parent-map enumeration on 45 small instances;
- gives exactly 1/K for each of 5,427 feasible labelled outcomes when all
  coefficient choices and label-allocation probabilities are evaluated rationally;
- produces 225 feasible samples;
- agrees with the two-profile closed form on 36 further cases and validates the
  separate table-free sampler on all 36;
- counts and samples a 300-vertex instance (100 profile-1 vertices, 100
  profile-1/3 vertices, 100 zero vertices), whose count has 565 decimal digits;
- uses the separate table-free sampler on 30,000 vertices (10,000 of each of
  these profiles), and independently validates its generated tree; the count
  has 385,653 bits.

The large example illustrates compression; it is not a general benchmark claim.
The test record is `verification-results.json`.

The original PPM references already permit repeated columns. El-Kebir et al.
2015 discuss collapsing identical columns for reconstruction; this does not
establish preservation of all labelled counts or the uniform distribution.
Qi et al. 2019, Theorem 11, prove #P-completeness already for two **samples**;
that is different from two **profiles**, so the current result does not
contradict their theorem. Their source is
<https://doi.org/10.1186/s13015-019-0155-6>; the earlier reconstruction source is
<https://doi.org/10.1093/bioinformatics/btv261>.

A bounded primary-source search combined perfect phylogeny mixture with
distinct/equal profiles, exponential generating functions, Lah numbers, and
counting/sampling. No direct previous statement of this compression theorem was
located. Tree-generating functions elsewhere in perfect-phylogeny literature
often concern binary genealogy refinements of a fixed haplotype phylogeny,
which is a different model. A further specialist literature audit is warranted.

Remaining before integration: independent theorem review; a complete matching
Lean development of the typed-tree decomposition, labelled coefficient count,
and sampler (not merely the local equal-child lemma); paper/metadata update and
fresh archive generation. The present frozen main package has not been changed.
