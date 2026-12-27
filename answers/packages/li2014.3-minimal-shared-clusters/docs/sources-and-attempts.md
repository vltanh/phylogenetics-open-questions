# Sources, scope, and research record

## Exact source question

Catalogue ID: `li2014.3`. Topic: reconstruction and reconciliation from multiple input trees. The catalogue asks whether one can efficiently obtain a longest cluster sequence of minimal clusters for two multifurcating trees, and explicitly singles out minimizing the common descendant-leaf union of two sibling sets.

Primary source:

- Zhijiang Li, *Fixed-Parameter Algorithm for Hybridization Number of Two Multifurcating Trees*, Dalhousie University master's thesis, **August 2014**. [Primary PDF](https://dalspaceb.library.dal.ca/server/api/core/bitstreams/fe7f80da-348a-4971-8193-d08e4fba8475/content).
- Section 2.1, p. 14: ordinary labelled leaves, a labelled unary stem root `rho`, and nonroot internal vertices with at least two children.
- Section 7.1, pp. 83–84: cluster means an equal descendant-leaf union of selected siblings under a parent in each tree, with at least two leaves. Soft polytomies permit grouping selected children. Lemma 17 supplies the background cluster reduction for hybridization number.
- Section 7.1, p. 84: parent-pair/child-subset enumeration has a bound exponential in maximum degree.
- Algorithm 3, p. 85: the heuristic handles more limited subtree/child-union cases; it is not an exhaustive search over arbitrary unions on both sides.
- Chapter 8, p. 96: asks for the longest minimal-cluster sequence and efficient minimum shared sibling union.

The thesis title page says August 2014 and copyright 2014. Li–Zeh's ESA 2017 bibliography lists the thesis as 2015; the original title-page date controls this citation and the existing catalogue ID is retained.

## Later primary work and novelty boundary

Zhijiang Li and Norbert Zeh, *Computing Maximum Agreement Forests without Cluster Partitioning is Folly*, ESA 2017, LIPIcs 87, 56:1–56:14. [DOI and article](https://doi.org/10.4230/LIPIcs.ESA.2017.56); [full PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol087-esa2017/LIPIcs.ESA.2017.56/LIPIcs.ESA.2017.56.pdf).

Its Section 3 presents reduction techniques for binary trees and points out that multifurcating variants are more involved. Section 3.4 describes shared hard-clade partitioning in that presentation. This does not itself supply the arbitrary-degree two-sided sibling-union search and longest soft-polytomy sequence theorem proved here.

The initial targeted search checked the thesis, this later primary article, and terms concerning minimum common clusters, shared sibling unions, and longest multifurcating cluster sequences. The final publication check then identified the concurrent draft described below. Publication priority remains unconfirmed. The connected-component calculation is the familiar join of two partial partitions; no novelty is claimed for that elementary operation by itself.

### Concurrent PR #51

[PR #51](https://github.com/vltanh/phylogenetics-open-questions/pull/51), *Minimum common soft clusters and longest reduction sequences*, was prepared during the same batch. Its [README](https://github.com/vltanh/phylogenetics-open-questions/blob/6ccf1dfd28318664fcd6f459f06d08d6b57a89c2/li2014.3-soft-cluster-reduction/README.md) and [paper](https://github.com/vltanh/phylogenetics-open-questions/blob/6ccf1dfd28318664fcd6f459f06d08d6b57a89c2/li2014.3-soft-cluster-reduction/docs/paper.tex) were reviewed at head `6ccf1dfd28318664fcd6f459f06d08d6b57a89c2` on 2026-11-29. That draft uses pair-seed closure for arbitrary finite hard-clade families, then a hierarchy-exchange argument and literal quotient transport to prove longest-sequence optimality.

| Stated arithmetic/indexed-operation bound | Concurrent pair-closure draft | This component-search draft |
|---|---:|---:|
| Minimum search, arbitrary family of `m` hard clades | O(m n³) | No matching arbitrary-family runtime claim |
| Complete sequence, arbitrary family | O(m n⁴) | Structural optimality proved; no matching runtime claim |
| Minimum search, two rooted trees | O(n⁴) | O(n³) |
| Complete sequence, two rooted trees | O(n⁵) | O(n⁴) |

This package is a complementary treatment: faster stated two-tree bounds, explicit nonnegative integer weighted candidates, a complete fixed-parent component representation, and an independently derived contraction-diamond/refinement proof. The polynomial-solvability and longest-sequence conclusions overlap the concurrent draft; they are not presented as a separate first-resolution discovery. Both packages are source-reviewed, uncompiled drafts. This note does not assert new lower bounds or optimality of either running-time bound.

### Established adjoint/patchwork background

Andreas Dress, Vincent Moulton, Mike Steel and Taoyang Wu, *On Patchworks and Hierarchies*, 2012. [Primary arXiv record](https://arxiv.org/abs/1202.2460); [primary PDF](https://arxiv.org/pdf/1202.2460).

Section 2 defines the adjoint of a cluster family through compatibility. Proposition 4.2 and Lemma 4.3, printed p. 5, prove that the adjoint is a saturated patchwork, including the intersection, union, and difference closure for crossing clusters. These are established background for the closure facts used in our diamond argument; our Lean source independently reproves them. No new general closure theory is claimed. This primary source was inspected after the concurrent draft brought the specific attribution to attention.

## Scope decisions

- “Soft” describes permitted refinements of a tree polytomy. It is unrelated to a network's softwired displayed-cluster set.
- The unary labelled stem is omitted. It cannot produce a smaller nontrivial sibling union.
- A proper subset of the current ordinary leaves is not required. Counting the final residual pair is equivalent to a final whole-set contraction. Omitting that term changes every nonempty complete sequence length by the same one.
- Current blocks count as single leaves; original block cardinalities are not carried forward as unit weights.
- The minimum search supports nonnegative integer weights. Arbitrary zero-weight ties can hide proper feasible subsets; cardinality tie-breaking restores inclusion-minimality. The executable sequence mode uses unit current-leaf weights.
- The sequence theorem is proved for arbitrary finite hard-clade families. Its algorithmic O(n³)/O(n⁴) bounds are for two trees.
- This is not a new hybridization-number algorithm or a reproof of the source's hybridization additivity lemma.
- The hierarchy quotient is defined concretely as nonempty projected original clades plus singleton current blocks. The formal proof constructs this tree and proves its legal-sibling-union equivalence. It does not separately formalize an isomorphism theorem for a vertex-by-vertex imperative tree implementation.
- Finite combinatorial statements are proved in the Lean source. Asymptotic operation counts, finite bit-cost analysis, and Python execution are not formalized as a machine-cost semantics.

## Routes screened before selecting this question

1. **`jin2007.1`, fixed-tree maximum-parsimony network augmentation.** The original model adds HGT arcs through subdivisions, imposes temporal feasibility, and uses sitewise softwired parsimony. Existing hardness of scoring an arbitrary given network does not itself give an augmentation reduction from a fixed tree. No correct new reduction was established, so this route was parked rather than represented as solved. Primary DOI: [10.1093/bioinformatics/btl313](https://doi.org/10.1093/bioinformatics/btl313).
2. **`phipps2012.1/.2`, minimum-face COOP networks.** A precise new reduction beyond known one-face conditions was not obtained during the source screen. No conclusion is claimed.
3. **`fischer2015.1`, softwired-parsimony approximation on tree-child networks.** A 2025 primary paper already provides a 2-approximation, so rediscovering that result would not be useful. No new approximation barrier was established. [Primary 2025 manuscript](https://cris.maastrichtuniversity.nl/ws/files/239855656/Kelk-2025-A-2-approximation-algorithm-for-the-softwired.pdf).
4. **`li2014.3`.** The fixed-parent partition closure gave an immediate tractable route. The work then strengthened the minimum solver to a complete local family characterization, weighted search, literal quotient correspondence, and globally longest sequences. This is the selected package.

## Review and test record

Three collaborating agents independently reviewed the mathematical/source correspondence. In particular, the quotient argument was checked for swallowed hard clades, the strong diamond for intersecting minimal pairs, and refinement of a coarse contraction to the identical partition. The parent agent independently wrote `checks/independent_sequences.py`; the solver author wrote a separate executable-solver checker.

No Lean compilation or executed axiom audit was performed. No external Palomar submission, Comparator run, NanoDa replay, human review, author contact, or publication-priority confirmation is claimed. The draft is ready to submit for those checks, with the dependency manifest pinned.
