# Independent source and mathematical audit

Date: 2026-11-29. Reviewer: a separate OpenAI Codex agent. This is a
mathematical and source inspection, not human peer review or Lean kernel
verification. No Lean compiler, axiom replay, or Palomar Comparator was run.

## Findings

The missing-color reduction is correct for arbitrary locus sizes and
arbitrary vertex color lists. Selecting one omitted color per locus leaves
only unary palette constraints and global surjectivity. Surjectivity is
equivalent to choosing distinct allowed representatives for the colors,
provided that every other vertex also has a nonempty palette. Both
requirements are necessary; the proof and implementation retain both.

Enumerating the `q^k` missing-color maps and testing a color-covering
bipartite matching therefore decides the actual coloring problem. A
successful matching extends to a full coloring and supplies the requested
non-decisiveness witness for `q = 4`. Empty loci, repeated loci, taxa with
no incidences, and the early rejection when `n < q` are consistent with the
criterion. No hidden assumption of a coloring, matching, bounded locus
size, or bounded taxon count was found.

The initial implementation checked all Hall subsets before matching.
Following review, the main solver now uses augmenting paths directly;
the exponential-in-`q` Hall test remains an independent oracle. With at
most `q` color searches and `qn` bipartite edges, matching costs
`O(q^2 n)`. This supports the stated `q^k` times a polynomial bound even
when `q` varies. The bit-mask implementation's word-operation bound is
explicitly restricted to fixed `q`. The exact polynomial `WorkBound` is
a dense loop-count envelope; it is not a formal Python running-time
semantics. No optimality claim for the exponential base is supported.

## Lean and Palomar inspection

The proof of `noRainbow_iff_missing` selects actual omitted colors.
`surjective_palette_iff` proves both directions of the representative
criterion, including extension to all vertices. The main characterization
then invokes Mathlib's finite Hall theorem with colors as the finite index
type and vertices as the neighborhood type. The signature of
`Finset.all_card_le_biUnion_card_iff_existsInjective'` was checked against
available Mathlib source. The finiteness and equality hypotheses in the
draft are appropriate. Negation gives the advertised empty-palette or
Hall-defect certificate.

The formalization covers the new combinatorial characterization, exact
numbers of finite maps and subsets, and the four-color arithmetic
specialization. Steel--Sanderson's equivalence between tree uniqueness
and the four-way partition property is cited background. Matching's
algorithmic running-time proof and the Python program are not formally
verified; the manuscript and README identify these boundaries.

Review found and corrected a concrete packaging error: the first
signature-extraction regex crossed the direct proof of
`hall_subset_count` and duplicated `four_color_work_bound` in both Palomar
modules. The main theorem now uses an explicit `by` block, the modules
were regenerated, and the checker requires each target exactly once and
forbids crossing another theorem declaration. Independent reinspection
and execution of the source-only synchronization check confirmed:

- Eight distinct target declarations, with identical signatures.
- Identical copied shared definitions.
- No `sorry`, `admit`, or added axioms in Defs, Main, or Solution.
- Intentional theorem holes confined to Challenge.
- No import of Challenge into the Solution dependency graph.

These are static checks, not a claim that elaboration or kernel checking
has succeeded. The test sources and recorded results were inspected:
13,886 coloring cases and 2,401 matching-versus-Hall cases, totaling
16,287. Their exhaustive enumerator checks literal surjectivity and
rainbow conditions independently of the missing-map algorithm.

## Prior-art boundary

The public [2020 preprint](https://arxiv.org/abs/2002.09722) gives the
doubly exponential locus-parameter bound in Theorem 6 and asks for an
improvement in Section 8. Its Section 7 **already introduces omitted-color
variables**. The manuscript now credits that observation. The candidate
contribution is the polynomial elimination of the remaining assignment
variables and resulting single-exponential locus bound, together with
its list-coloring generalization.

The [2021 exact-algorithm preprint](https://arxiv.org/abs/2104.02103)
improves dependence on the number of taxa in uniform hypergraphs. That
parameter is different from the original number of loci, whose sizes may
be arbitrary. It does not state the bound obtained here.

The [2022 journal record](https://pubmed.ncbi.nlm.nih.gov/34784284/)
and abstract were checked, but the full article
([DOI](https://doi.org/10.1109/TCBB.2021.3128381)) could not be accessed.
Publisher, exact-title, DOI, and author-repository searches did not close
that gap. The later [Fischer--Pott discussion](https://doi.org/10.1007/s11538-025-01457-7)
was also checked. Targeted searches did not locate a matching published
single-exponential locus bound. This is evidence for a draft priority
assessment, not a proof of novelty; checking the full 2022 article remains
a concrete outstanding bibliographic task.

## Disposition

No mathematical defect was found in the finite characterization or the
updated matching algorithm. The identified packaging defect has been
corrected and rechecked at source level. The package remains an
uncompiled research draft with the stated priority limitation. It should
not be described as kernel verified or as having completed Palomar checks.
