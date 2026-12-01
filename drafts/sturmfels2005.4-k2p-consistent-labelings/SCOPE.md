# Scope and research record

## Question addressed

`sturmfels2005.4`: determine the set of consistent Kimura two-parameter
edge labelings of a binary tree. The original source also asks for the counting
analogue of the Fibonacci numbers. This package gives a complete answer for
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
- Clark and Richmond (2015, p. 27) give the same recurrence and radical formula
  for nested convex topologies, indexed by [OEIS A007052](https://oeis.org/A007052).
  The contribution here is identifying this sequence with the K2P image and
  proving the lift-fibre counts. [Clark and Richmond](https://doi.org/10.2140/involve.2015.8.25)
- The Algebraic Phylogenetics database computes 10, 34, and 116 distinct
  Fourier coordinates for the three-, four-, and five-leaf binary trees with
  uniform root distribution. Each zero-sum assignment on all unrooted leaves
  corresponds to an assignment on the ordinary leaves, with the distinguished
  stem leaf supplying the unique state that makes the total zero.
  [Three leaves](https://algebraicphylogenetics.org/details/3-0-0-0-0-0-0-K2P),
  [four leaves](https://algebraicphylogenetics.org/details/4-0-0-0-0-1-0-K2P),
  [five leaves](https://algebraicphylogenetics.org/details/5-0-0-0-0-2-0-K2P).
- Searches through November 30, 2026 did not locate a published identification
  of the all-tree K2P count with this sequence or a full lift-fibre formula.

## Formal correspondence

The Lean statements concern literal recursively represented binary trees, raw
edge labels, ordinary-leaf Klein-four inputs, and their induced edge labelings.
The custom inductive types are copied under identical canonical namespace names
into the standalone Challenge. Counts are finite cardinalities of actual sets.
`Counting.lean` supplies an explicit bijection from its sparse local records to
raw locally consistent labelings before applying the count recurrence.
`Fibres.lean` supplies equivalences decomposing actual leaf-input fibres.

All numbered mathematical results of `docs/paper.tex` have matching
theorems verified in Lean. The graph-path picture is explanatory. The published Fourier change of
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

## Review record

Independent agent reviews checked the input map, root-edge convention, local
completion, code-to-image bijections, fibre decomposition, transfer formula,
and radical formula against the paper. The exact checks and package-signature
check were rerun. All 13 paired targets passed the pinned Lean build and
sandboxed Comparator with Lean's default kernel. The enforcing axiom audit
covered 337 declarations. NanoDa was disabled in the local run. The rebuilt
PDF was checked for clipping.
