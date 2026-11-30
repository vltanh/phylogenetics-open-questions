# Scope and research record

## Question addressed

`sturmfels2005.4`: determine the set of consistent Kimura two-parameter
edge labelings of a binary tree. The original source also asks for the counting
analogue of the Fibonacci numbers. This package proposes a complete answer for
every binary tree, together with exact fibre multiplicities and reference
indexing algorithms.

The original tree-to-label map, including the added root edge, is retained.
Choosing an ordering of children does not quotient labelings by graph
automorphisms. Counts refer to labelings on the fixed tree's edges.

## Prior work and novelty boundary

- Sturmfels and Sullivant, *Toric ideals of phylogenetic invariants*,
  [arXiv:q-bio/0402015](https://arxiv.org/abs/q-bio/0402015), Section 3,
  Examples 10 and 15 and Lemmas 11–12, already prove K2P friendliness and
  general gluing. Section 6.5 gives the ten tripod labels and leaves the
  whole-tree image/counting problem explicit. The new package does not claim
  the general gluing lemma as a discovery.
- The paper is indexed under both DOI
  [10.1089/cmb.2005.12.204](https://doi.org/10.1089/cmb.2005.12.204) and
  [10.1089/cmb.2005.12.457](https://doi.org/10.1089/cmb.2005.12.457).
  The catalogue's `.204` identifier is valid and was retained.
- The later primary paper
  [*The model-specific Markov embedding problem for symmetric group-based models*](https://pmc.ncbi.nlm.nih.gov/articles/PMC8429190/)
  discusses friendly labelings and their group-model setting. It confirms
  that local representative extension is established background.
- The current [Macaulay2 `phyloToricLinears` documentation](https://macaulay2.com/doc/Macaulay2-1.25.05/share/doc/Macaulay2/PhylogeneticTrees/html/_phylo__Toric__Linears.html)
  describes computing linear coordinate equivalences. This package does not
  claim to invent the use of those equivalences in invariant computation.
- Searches for K2P consistent-labeling counts, the source's Fibonacci question,
  and the numerical sequence did not locate the closed count or the complete
  fibre formula. Search date: 2026-11-29. Absence from those searches is not a
  proof of novelty. The contribution remains a research draft awaiting review.

## Formal correspondence

The Lean statements concern literal recursively represented binary trees, raw
edge labels, ordinary-leaf Klein-four inputs, and their induced edge labelings.
The custom inductive types are copied under identical canonical namespace names
into the standalone Challenge. Counts are finite cardinalities of actual sets.
`Counting.lean` supplies an explicit bijection from its sparse local records to
raw locally consistent labelings before applying the count recurrence.
`Fibres.lean` supplies equivalences decomposing actual leaf-input fibres.

All numbered mathematical results of `docs/paper.tex` have matching full proof
drafts. The graph-path picture is explanatory. The published Fourier change of
coordinates is cited background. Python ranking and unranking are separately
tested utilities, not formally verified code. No probabilistic tree-recovery
guarantee or new nonlinear-ideal generating theorem is claimed.

## Strengthening identified but not promoted into the paired paper

There is a natural candidate extension to a finite abelian group `G` with an
index-two subgroup `H`: keep singleton labels on `H` and collapse `G \ H` to
one label. This need not be an automorphism-orbit partition and need not split
as `Z₂ × H`; it includes the `Z₄` partition `{0}`, `{2}`, `{1,3}`.

Writing `q = |H|`, oriented local sums suggest root counts combine as
`(a,b),(c,d) ↦ (qac+bd, q(ad+bc))`. With `u=qa`, `v=b`, this is multiplication
of `u+sqrt(q)v`. It suggests the shape-independent count

`((q+sqrt(q))^n + (q-sqrt(q))^n)/(2q)`

and `q^p` group lifts, with the same path interpretation. The local decomposition
uses `h-g` in the odd coset, so the nonsplit case should also work with explicit
edge orientations. The two agents independently derived the transfer algebra.
This extension is **not a theorem of the present paper or Palomar package**:
the general group, directed incidence conventions, and all-group fibre
equivalences remain to be written and formally matched. It was recorded so that
the complete K2P result is not delayed by a separate generalization.

## Remaining gates

1. Elaborate and kernel-check the supplied Lean source with the pinned versions.
2. Execute the axiom audit, sandboxed Comparator, and NanoDa.
3. Obtain independent human mathematical and novelty review.
4. Develop the index-two generalization only with the actual group-label map
   and matching formal proof; the transfer recurrence alone is insufficient.

## Review record

The parent agent and an independent research agent checked the actual input map, root-edge convention, local completion, code-to-image bijections, fixed-total fibre decomposition, transfer multiplication, and radical formula against the paper. No mathematical or obvious source blocker was found. The parent reran the exact checks and package-signature check. This is source review, not Lean elaboration or kernel verification. All four final PDF pages were rendered and inspected; citations and cross-references resolve.
