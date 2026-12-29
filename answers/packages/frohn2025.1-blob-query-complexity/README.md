# Quadratic reconstruction of the tree of blobs from quarnet splits

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Lean statements](lean/palomar/BlobQueries/Challenge.lean) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

A query on four taxa returns the nontrivial bridge split of their induced network, or reports that none exists. On a binary semi-directed phylogenetic network of arbitrary level, the reduced tree of blobs can be recovered from these responses. For $n\ge4$ taxa the worst-case number of requests of an optimal exact deterministic algorithm lies between

$$
\left\lceil\frac{n(n-1)}{12}\right\rceil
\quad\text{and}\quad
B(n)=\left\lfloor\frac{(n-3)(3n-7)}4\right\rfloor.
$$

The [adjacency implementation](checks/scan.py) takes quadratic time with unit-cost access to splits. This gives the quadratic bound asked for by [Frohn et al.](https://doi.org/10.1016/j.jcss.2025.103655) and [Huber et al.](https://doi.org/10.1007/s11538-025-01510-5). A full quarnet supplies its split, but reading a large graph can cost more than a single oracle operation. The lower bound concerns split responses.

## How the queries work

The local answer can be resolved even when the quartet in the final tree is unresolved. The [bridge criterion](lean/BlobQueries/Entry.lean) identifies the local splits as the common splits of all switching trees restricted to the query. The same criterion describes the global splits.

When inserting a leaf, inspect each internal vertex of the current common tree. Pick a representative from each incident branch. A [tournament](lean/BlobQueries/Probe.lean) eliminates branches that cannot contain the attachment. Its last vote doubles as a verification query. The surviving arrows specify an edge to subdivide or a connected subtree to contract. The [Lean algorithm](lean/BlobQueries/Reconstruct.lean) computes the oriented split system. Its proof counts every issued request, including unresolved answers and repetitions.

The [lower bound](lean/BlobQueries/Necessary.lean) uses a family of networks with two columns feeding hybrids. Grouping any chosen pair of taxa changes the global tree but is invisible on all queries missing either taxon.

## Inference from gene trees

Under the local identification in [TINNiK](https://doi.org/10.1186/s13015-024-00266-2), a strict equality pattern of exact quartet concordance factors identifies the split even when its coordinate is smallest. The resulting tree gives the whole B-quartet table in $O(n^4)$ time for this input promise. Closure of arbitrary inconsistent quartet labels is a separate question.

The [guarded estimator](lean/BlobQueries/Biological.lean) always issues at most $B(n)$ valid requests. For a minimum positive coordinate gap $\gamma$ on the exact trace, using threshold $\gamma/2$ and $M$ independent true gene trees gives

$$
\Pr(\text{incorrect tree or abort})\le 6 B(n)\exp(-M\gamma^2/8).
$$

Queries may share the same gene trees. The threshold $M^{-1/4}$ gives pointwise consistency without a known gap.

## Verification scope

Lean proves the graph and query bounds for a rooted acyclic network, the common-tree algorithm, the CF decoding and sampling results. The manuscript explains the semi-directed reduction, the time analysis and the use of generic coalescent identifiability. The [centroid algorithm](checks/reconstruct.py) supplies another search method. Its formal bound of $14n^2$ requests assumes explicit geometric and update contracts. The $B(n)$ bound is independent of those contracts.

The-Anh Vu-Le directed the research. Codex assisted with mathematical analysis, manuscript preparation, formalization and verification. The result is a draft with automated review and local Lean verification. [Apache-2.0](LICENSE).
