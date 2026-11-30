# Source and novelty audit

Search date: **2026-11-29** (America/Chicago). Result status: **Partial**.

## Original question and exact definitions

Moulton, Spillner and Wicke, *Phylogenetic Diversity Indices from an Affine and
Projective Viewpoint*, Bulletin of Mathematical Biology 86 (2024), 103:

- Version of record and full text: <https://doi.org/10.1007/s11538-024-01332-x>.
- Author manuscript: <https://ueaeprints.uea.ac.uk/id/eprint/95722/1/pd_indices_R2.pdf>.
- Preprint record: <https://arxiv.org/abs/2403.15842>.
- Section 2, equation (4): cluster Fair Proportion coefficients.
- Section 3: the immediate proper-subcluster relation `ch(C)`.
- Section 6, equations (19) and (20): generalized Equal Splits coefficients and
  linear score. The paper's three cases are matched explicitly by
  `esCoeff_source_cases`; the combined recurrence is not a different index.
- Section 6, Theorem 6.3: completeness is prior work, reproved for the constructed
  coefficients in this draft.
- Section 8: requests weighted cluster/split coincidence criteria. The present
  characterization handles the FP/ES pair uniformly over all strictly positive
  weights. It does not assert the whole question is solved.

The full relevant definition, theorem and conclusion sections were reviewed;
the author's complete PDF was available. No theorem from this article is an
unproved custom Lean axiom or a hypothesis assuming the result sought here.

## Related prior results

1. Wicke and Steel, *Combinatorial properties of phylogenetic diversity indices*,
   Journal of Mathematical Biology 80 (2020), 687-715.
   <https://doi.org/10.1007/s00285-019-01438-0>;
   author PDF <https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/wicke.pdf>.
   Theorem 4 characterizes coincidence on rooted **binary** trees for all positive
   edge lengths by semi-balanced shape. Its complete statement and proof were
   read. It does not cover arbitrary overlapping cluster systems.
2. Manson and Steel, *Spaces of Phylogenetic Diversity Indices: Combinatorial and
   Geometric Properties*, Bulletin of Mathematical Biology 85 (2023), 78.
   <https://doi.org/10.1007/s11538-023-01183-y>.
   Sections 2-3, Proposition 8, Corollary 9 and the consistency discussion were
   reviewed. Corollary 9 is explicitly binary; its proof mentions extending the
   Wicke-Steel argument to nonbinary trees. The present draft does not claim
   novelty merely for allowing multifurcations or rediscovering tree equality.
   Their tree-based space and symmetry conditions are distinct from unrestricted
   maximal-subcluster incidence in the 2024 definition.

Completeness, coefficient isolation for linear maps, finite acyclic recursion,
and additive singleton calibration are elementary or established tools. The
contribution claimed is their precise combination into the explicit local
criterion, universal ranking equivalence and positive witness construction for
the authors' unrestricted generalized ES definition. The four-taxon cancellation
example records the exact remaining weighted boundary.

## Search coverage and limitations

Both web search engines were used, including stronger-source verification. Queries
included the exact 2024 title, exact author names and year filters, and:

- `"equal splits" "cluster systems" coincidence`
- `"fair proportion" "equal splits" "regular" clusters`
- `"equal splits" "weighted cluster system"`
- `"phylogenetic diversity" "fractional" "cluster"`
- `"fair proportion" "equal splits" "non-binary" coincidence`
- `"fair proportion" "equal splits" "nonbinary"`
- the 2024 title with `2025` and `2026`.

The exact local fractional-child criterion and positive singleton reversal theorem
were not found in the retrieved primary literature. This is a bounded search,
not proof that no earlier or unindexed result exists. No citation count or
aggregator summary is used as mathematical evidence. The source audit deliberately
credits known tree results instead of presenting them as new solutions.

Repository coverage and exclusions are separately preserved in
`REPOSITORY_AUDIT.md`. The chosen ID had no prior work in the audited main tree,
all-state PR search, or screened remote branches. The package changes only this
question directory.

## Continuation on 2026-11-30: fixed positive weights

The continuation strengthens the same question and PR rather than opening a
second PR for the same ID. New searches used both engines, including:

- `"fair proportion" "equal splits" "cluster" coincidence positive weights`
- `"phylogenetic diversity" "Equal Splits" "three" clusters`
- `"cluster systems" "Equal Splits" weights`
- `"fair proportion" "equal splits" ("stationary" OR "circulation" OR "triple" OR "triples")`
- `"Equal Splits" ("cancellation" OR "circulation" OR "stationary")`
- `"Fair Proportion" "cluster" ("triples" OR "rank-three" OR "rank three")`
- the exact 2024 title and coincidence terms with 2025/2026 filters.

The retrieved phylogenetic sources were the 2024 definitions, the previously
credited tree results, and papers comparing tree indices with phylogenetic
diversity or studying extinction robustness. No retrieved primary source gave
the rank-three center-balance formula, its positive-feasibility graph criterion,
or the unrestricted-rank one-source application to these cluster indices.
This remains a bounded search rather than a certified priority claim.

The graph criterion uses standard finite Markov-chain and circulation ideas.
Those ideas are explicitly credited, with no novelty claim, to the established
theory documented in Levin, Peres and Wilmer, *Markov Chains and Mixing Times*
(2009), Sections 1.5–1.7, particularly Proposition 1.14 and Corollary 1.17:
<https://www.stat.berkeley.edu/~aldous/260-FMIE/Levin-Peres-Wilmer.pdf>.
The primary text's existence, uniqueness, and communication-class discussion
was checked. The package gives its own finite singular-matrix/absolute-value
proof so that a stationary-distribution theorem is neither a custom axiom nor
an unproved hypothesis.

The added application is source-faithful: completeness supplies zero-sum
discrepancies; literal FP/ES weighted scores are connected to the flow equations;
and the rank-three coefficient table is transported from an exhaustive rational
recurrence certificate through proved cluster restriction and injective
relabelling. No matrix-kernel identity alone is presented as closure. The graph
condition decides positive feasibility and returns a constructive weighting or
a taxon-cut certificate that excludes every strictly positive weighting.

The rank-three fixed-weight subproblem is characterized on arbitrarily many
taxa. The catalogue status stays Partial because higher-rank discrepancies with
several positive coordinates and further index/split pairs remain outside the
structural characterization. The candidate graph-family continuation in
`NEXT_STEPS.md` is not an additional claimed theorem.
