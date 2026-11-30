# Verification record

The pinned Lean build passed, and all thirteen Solution targets passed the axiom audit. The following record describes the initial source review.

**Result status: Claimed (solved), `brejova2017.4`.**
**Formal status: source-reviewed, uncompiled Lean draft.**

## Mathematical review

Two agents independently checked the following points:

- Equal root-to-leaf offsets alone do not ensure a valid reconciliation.
  The all-pair species-distance bound supplies exactly the missing ancestor
  compatibility, by the common-prefix identity.
- Necessity begins with an arbitrary reconciliation map. The common offset,
  affine depth formula and pair bounds are derived from its properties.
- Sufficiency constructs a map on the quotient of leaf rays; it is not an
  assumed gluing operation. The source proves representative independence.
- The gene domain is its nonnegative core. Only the species tree receives a
  stem, which can be truncated to `max(b,0)`.
- Offset `b` can be negative with missing species; neither code nor theorem
  imposes a false nonnegativity condition.
- The variable `z=αx` removes all bilinearity. Positive `α` makes substitution
  reversible. Vertex charts and open edge charts handle root endpoints exactly.
- The full leaf map may be many-to-one; distinct gene leaves still have positive
  gene distance, so off-diagonal ratios remain valid.
- The algorithm keeps all original species edges, including unsampled branches.
- Fourier–Motzkin combines strict flags with logical OR and divides only by
  positive normalizers. Rational lifting handles singleton and unbounded intervals.
- Default output contains constant-size data per cell and one full map, preserving
  the stated cubic arithmetic bound. Optional materialization of all maps is
  explicitly allowed an `O(N⁴)` upper bound.

## Source checks

The definitions of prefix rays, their quotient, ancestry and the finite gene core
are copied verbatim into the independent Palomar Challenge. The copied block
includes the proofs required to make the quotient operations well defined.
It does not import the proof library. Cell definitions are independently copied
in the same way. The Solution uses exactly the Challenge theorem headers.

All 13 target headers, explicit binder order, namespace context and canonical
blocks are synchronized. The source scanner permits admissions only in the
intentional Challenge target holes. Pinned Mathlib API signatures used for
quotient lifting and representative induction were inspected. Independent review
checked the list induction, positive division, diagonal cases, cancellation,
strict root domains and final local equivalence.

The main statement correspondence is in the paper's final section and
`lean/scripts/targets.json`. Numbered Theorem 6 is the local chart equivalence
under explicit height identities. The immediately following graph application
takes its union over the exhaustive root charts.

## Executed exact checks

`checks/results.json` records the reproducible run:

| Check | Count |
| --- | ---: |
| Input instances | 364 |
| Geometric / leaf-criterion / linear-cell comparisons | 31,355 |
| Constructed complete reconciliation witnesses | 272 |
| Scale-projection probes, including boundaries | 1,207 |

The independent checker follows a separate bottom-up algorithm: map each gene
parent upwards from every child and require all candidate points to coincide.
It does not use the leaf criterion, cell equations, Gaussian elimination or
Fourier–Motzkin to decide geometric compatibility. Every calculation uses
`fractions.Fraction`.

Cases include all 27 maps between the chosen three-leaf models; unequal heights;
all prescribed/unprescribed root combinations; different topologies; repeated
copies; missing species; nonbinary nodes; singleton inputs; exact fixed-scale
feasibility; the closed `α=3/2` boundary for two edges; and a false positive for
the weakened root-offset condition.

## Paper, metadata and archive

The paper is typeset from its included LaTeX source. Every final PDF page is
rendered for visual review; the final file hash and review result are recorded
in `checks/pdf_review.json`. Official v0.4 metadata validation and source-interface
checks are performed before the deterministic archive is frozen. The archive
contains source, paper, examples, checker results and independent interfaces.

## Not executed / outside formal targets

No Lean elaboration, compilation, kernel verification, executed axiom audit,
Comparator, NanoDa, human peer review, original-author endorsement or Palomar
registry submission was performed. The actual finite graph representation,
finite chart coverage and arithmetic-operation accounting have full paper
arguments but are not separately mechanized. The Python parser, eliminator,
graph traversal and output serialization are not Lean-refined programs.

These boundaries concern proof tooling and implementation coverage. The draft's
mathematical claim addresses the complete selected unknown-scale question under
its original positive-edge, simultaneous-event definition.
