# Question selection and novelty audit

**Question:** `haws2011.1`. **Category:** Distance-based inference.
**Audit:** November 29, 2026 (America/Chicago). **Repository base:** `0960bcc`.

## Exact problem and priority

The catalogue points to Conjecture 1 in Haws, Hodge and Yoshida (2011),
*Optimality of the Neighbor Joining Algorithm and Faces of the Balanced Minimum
Evolution Polytope*. The conjecture says that TBR adjacency of binary trees
implies adjacency of their BME vectors. The source already proves the SPR case
and asks explicitly for the stronger TBR case. This is a long-standing finite
polyhedral problem with a clear unrestricted target. A positive result also
describes the relation between a standard tree-search neighbourhood and the
polytope's edge graph.

## Repository screening

The coordinating agent enumerated the 286 PRs available at the initial audit,
searched their titles and bodies, checked repository main and branches, and
found no exact `haws2011.1`, `haws2011`, or Haws/Fiorini topic match. The research
agent separately searched PRs for Haws, TBR, BME and balanced minimum evolution.

Related BME work was checked for cross-question overlap:

- PR #78 treats lower coordinate facets.
- PR #94 treats two-taxon split facets.
- PR #186 concerns the Kleinman optimal radius problem.

These do not attempt the TBR-edge conjecture or the four-reconnection argument.
This package neither modifies the question catalogue nor extends an existing
question directory. The screening conclusion concerns the audited repository
state; it does not assert knowledge of private work.

## Primary-source literature

1. **Haws, Hodge and Yoshida (2011).** *Bulletin of Mathematical Biology* 73,
   2627–2648. [DOI:10.1007/s11538-011-9640-x](https://doi.org/10.1007/s11538-011-9640-x).
   [arXiv:1004.2073, v2](https://arxiv.org/pdf/1004.2073).
   Theorem 1 proves SPR implies BME adjacency. Section 6, Conjecture 1 states
   the TBR question. Appendix A gives the split-distance calculation and
   finite perturbation argument. We use these results with the normalization
   `w_ij = 2^(1-d_T(i,j))`, where `d_T` counts edges.

2. **Forcey, Keefe and Sands (2017).** *Split-facets for balanced minimal
   evolution polytopes and the permutoassociahedron*. *Bulletin of Mathematical
   Biology* 79, 975–994.
   [DOI:10.1007/s11538-017-0264-7](https://doi.org/10.1007/s11538-017-0264-7).
   [arXiv:1608.01622, v5](https://arxiv.org/pdf/1608.01622).
   Lemma 6.1 characterizes equality in the equivalent within-part split
   inequality. Its facet statement assumes both sides contain at least three
   leaves, exactly the case where both TBR attachment edges can change.
   Smaller cases are handled by the published SPR theorem.

3. **Eickmeyer, Huggins, Pachter and Yoshida (2008).** *On the optimality of the
   neighbor-joining algorithm*. *Algorithms for Molecular Biology* 3, 5.
   [DOI:10.1186/1748-7188-3-5](https://doi.org/10.1186/1748-7188-3-5).
   [Full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC2430562/).
   Establishes the relevant polyhedral setting and reports small-order edge
   and nonedge data. The flat-profile construction in this package is
   consistent with the seven-taxon nonedges; we do not claim those data as new.

4. **Catanzaro, Pesenti and Wolsey (2020).** *On the balanced minimum evolution
   polytope*. *Discrete Optimization* 36, 100570.
   [DOI:10.1016/j.disopt.2020.100570](https://doi.org/10.1016/j.disopt.2020.100570).
   Checked as subsequent work on the same polytope; no TBR-conjecture resolution
   was located in the retrieved material.

Recent BME heuristic and relaxation papers were also screened through primary
publisher records. Their existence does not establish that the conjecture is
open, but neither the searches nor the located source discussions supplied a
resolution:

- [Bioinformatics 41(7), btaf361 (2025)](https://academic.oup.com/bioinformatics/article/41/7/btaf361/8169325).
- [Bioinformatics 42(8), btag591 (2026)](https://academic.oup.com/bioinformatics/article/42/8/btag591/8753560).

## Search coverage

Both available web search systems were used, preferring original papers and
publisher/arXiv records. Queries included:

```text
"TBR" "BME" "conjecture"
"TBR adjacency"
"BME polytope" "tensor"
"BME polytope" "gluing"
"balanced minimum evolution" "tree bisection" "adjacent"
"balanced minimal evolution" "TBR"
"BME polytope" "split" "product"
Haws Hodge Yoshida TBR conjecture 2025 2026
```

The split-product search matters because the reduction is short and might have
appeared under another terminology. No prior source for the new combined
argument was located. This is a documented negative search result, not a proof
of priority. A submission or PR must state that SPR adjacency and the split
face are **already answered in the literature**, and identify only the TBR
extension and broader profile criterion as claimed new.

## Claim strengthened beyond the conjecture

For any two distinct exposed marked-component edges, not necessarily generated
by rerooting, their four reconnections form an exposed face. It is a tetrahedron
exactly when both attachment profiles change; otherwise it is a nondegenerate
parallelogram whose diagonals cannot be polytope edges. The proof includes an
explicit correlation objective and exact positive gap. TBR fits the tetrahedron
case because different root edges in a fixed labelled component have different
profiles. The finite verification uses an actual seven-taxon flat example to
check that the broader hypothesis is necessary.

## Literature correction from the wider selection

The broader distance-inference audit excluded `rzhetsky1992.1` because the
arbitrary-bifurcating-tree ordinary-least-squares expected-length result was
already proved by Rzhetsky and Nei (1993), *Theoretical foundation of the
minimum-evolution method of phylogenetic inference*, *Molecular Biology and
Evolution* 10(5), 1073–1095
([primary source](https://academic.oup.com/mbe/article/10/5/1073/1037508)). It
must be recorded as answered in the literature, not presented as new work.
