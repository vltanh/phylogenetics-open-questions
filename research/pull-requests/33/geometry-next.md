# Geometry research: a second independent batch

This branch develops three theoretical questions from the geometry hub of
`questions.tsv`. The repository now keeps the catalogue and per-question
directories at its root; these are the current counterparts of the older
`random-notes/` paths in the task. The Fischer reference package supplies the
layout.

## Priorities and results

| Priority | Question | Reason for selection | Deliverable and boundary |
| --- | --- | --- | --- |
| 1 | `moulton2004.3` (2004), Tuffley-poset structure | A longstanding structural question, with an opportunity for exact compatibility tests and canonical witnesses. | [Forest upper constraints](moulton2004.3-forest-upper-constraints/): arbitrary-family upper-bound existence reduces exactly to explicit partial-split demands; for any nonempty family sharing its component partition, compatibility of the component split unions is necessary and sufficient and their union is the least upper bound. The proposed criterion for two forests with different partitions remains conjectural. |
| 2 | `amenta2007.1` (2007), faster and tighter BHV bounds | Practical relevance to repeated tree-distance calculations, and a certificate that can be checked without trusting an optimizer. | [Certified geodesic bounds](amenta2007.1-certified-geodesic-bounds/): partial feasible flows and more general pair allocations give lower bounds on actual orthant paths, with explicit squared gaps and stopping guarantees. A rational prototype emits replayable certificates. A separate working note develops a convex optimization characterization beyond the submitted Lean scope. |
| 3 | `yoshida2019.1` (2019), Stiefel containment | A precise obstruction could decide whether the proposed PCA spaces remain in tree space. | [Stiefel containment](yoshida2019.1-stiefel-containment/): a complete classification for finite Stiefel data in ultrametric space: rank one is contained; rank two is contained exactly when the two rows share no resolved rooted triplet; rank at least three is never contained, for at least three taxa. General ambient tropical linear spaces and extended-real inputs remain outside this classification. |

Three research agents worked independently on the three questions. The
coordinating agent audited the source claims and model boundaries, reviewed the
proofs, and implemented independent BHV certificate checks.

## Source audit and avoided duplication

- [Existing geometry PR 18](https://github.com/vltanh/phylogenetics-open-questions/pull/18)
  already covers Tuffley lower bounds, LST neighborhood extrema, compatible
  orderings, and symmetric tropical consensus. This branch adds different
  directories and does not repeat those results. PR 6 also already addresses
  tropical median counterexamples and signed means on metric stars.
- Moulton and Steel's [original paper](https://doi.org/10.1016/j.aam.2004.03.003),
  Proposition 4.3, already identifies rank-zero upper-bound existence with
  character compatibility and records NP-completeness. This is **not a new
  hardness result** of this branch. Gill, Linusson, Moulton and Steel's
  [regular-decomposition paper](https://liu.diva-portal.org/smash/get/diva2%3A214014/FULLTEXT01.pdf)
  already gives the Möbius function. The new package credits these facts and
  concentrates on explicit constraints and a canonical join in a defined class.
- Owen and Provan already gave an [exact polynomial-time BHV algorithm](https://doi.org/10.1109/TCBB.2010.3).
  The BHV package concerns quantitative certificates before exact optimization,
  and does not claim the first efficient geodesic algorithm. Its Python
  implementation is a research prototype rather than extracted Lean code.
- The tropical package uses the authors' actual tropical circuit definition,
  not the smaller tropical convex hull of the data. It credits the standard
  theorem that tropical maximal minors satisfy the Plücker relations. The
  rank-two calculation is proved directly from the two rows.

## What the checks establish

The Lean sources are **uncompiled proof drafts**, as permitted by the task.
Their mathematical statements, proof arguments, imported API names, and
Challenge/Solution alignment are reviewed at source level. No successful Lean
kernel check, axiom-dependency run, Comparator run, NanoDa run, or Palomar
submission is asserted. The main manuscripts distinguish their formal targets
from classical background and separate working notes.

Each package contains a manuscript, a pinned Lean project, an independent
Challenge and matching Solution, a Comparator configuration, formalization
metadata, audit instructions, and computational checks. Deliberate `sorry`
placeholders belong only to Challenge theorem statements; the proof libraries
and Solutions have no such placeholders or added axioms. The packages are
prepared for submission review; compilation and the Comparator are the next
verification gate.

Computational evidence is recorded separately from proof. In particular,
exhaustive small-forest checks do not prove the general two-forest conjecture,
and small-tree geodesic enumeration does not establish the arbitrary-size BHV
theorems. The mathematical proofs address the stated arbitrary-size results.

## Next gates

1. Compile the three pinned projects, run the standard-axiom audits, then run
   the independent Palomar comparators. Correct any elaboration issues without
   weakening the submitted statements.
2. For the Tuffley pair conjecture, prove local refinement of disjoint overlap
   hulls and amalgamation along the component-incidence forest. The package
   records the exact conjecture and computational evidence.
3. For the BHV convex extension, formalize the finite timed-path construction
   and the conic optimization argument. The rational timed-path checker
   already checks actual vertices, orthant compatibility, and exact energy.
4. For Stiefel containment, study sparse or extended-real matrices and ambient
   tropical linear spaces beyond the ultrametric specialization. The finite
   uniform-rank obstruction specifies why sparse models are a materially
   different next target.

No outside authors have been contacted and no submission has been made.
