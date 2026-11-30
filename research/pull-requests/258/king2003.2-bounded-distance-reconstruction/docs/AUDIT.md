# Independent review and verification record

Review date: 29 November 2026 (America/Chicago).

## Status and boundaries

The mathematical result is **Claimed**: a complete research proof is supplied,
but no external peer review is implied.  The Lean development has complete
source proof terms for its stated targets and has received independent source
inspection.  It has **not** been compiled or checked by the Lean kernel,
Comparator, or NanoDa.  No Palomar submission has been made.

The source inspection covered `Defs`, `Geometry`, `Projection`, `Gluing`,
`Main`, and the lower-bound definitions and proofs.  The mathematical review
also covered the manuscript's graph interpretation and algorithm.  Two
independent review agents checked the new upper-bound geometry; the root
reviewer additionally checked the lower-bound construction and its scope.

## Mathematical findings

The edge-depth definition agrees with Section 2 of King--Zhang--Zhou: it is
the maximum, over every directed original edge, of the distance from the tail
to the nearest original leaf beyond that edge.  The first-crossing proof
therefore remains valid when a long edge crosses the cover radius.  A covering
center for the chosen nearby leaf cannot leave the relevant branch, and the
triangle inequality gives the claimed `g+2r` bound.  Suppression preserves all
distances needed in applying this bound to the induced skeleton.

The projection minimum uses distances from the reconstructed skeleton even
when the original oracle does not reveal that center pair.  A center in a
direction away from the assigned covering center is close enough to supply
an observable minimizing score.  Every minimizer recovers the same geometric
gate.  For a binary original tree, an omitted leaf's gate is an original
degree-three vertex suppressed inside a skeleton edge.  Its fiber is exactly
the unique omitted component at that vertex.  The virtual gate is a terminal
of that component; no zero-length or new artificial pendant edge is needed.

All local real-leaf queries have distance at most `2r`; the center
reconstruction cutoff is at least `2(g+2r)`.  The arithmetic choice
`r=ετ/[4(2+ε)]` satisfies all necessary inequalities whenever
`τ≥(2+ε)g`.  The additional center in the singleton case preserves covering
but need not preserve separation.  The correct uniform count used in the
paper is `m≤2+2W/r`, rather than a smaller estimate that can fail for very
large radii.

The leading-constant lower bound uses actual unit-edge binary trees with
`4·2^h` leaves and edge-depth `h+2`.  For a cutoff below `2h+2`, their entire
truncated tables agree, although the central quartet differs.  This rules
out any coefficient below two for sufficiently large height.  It does not
rule out the endpoint `τ=2g`.  The formal distinctness witness uses two of
the three quartets; the oracle-equality proof works for all three.

## Complexity and credit

The manuscript explicitly precomputes all center distances by `m` traversals
in `O(m²)` time, so evaluating all scores costs `O(nm)`.  Direct path walks
also fit this bound.  Sorting gates and reconstructing fibers cost
`O(n log n)`.  The source of the optimized center routine is KZZ Theorem 5.1;
the source of exact bounded-degree additive reconstruction is Hein (1989),
with a rooted-triplet alternative credited to Kannan--Lawler--Warnow (1996).
These published routines are not claimed as new or reimplemented optimally
by the checker.

For fixed positive `ε`, the stated upper bound is genuinely subquadratic
when `τ/a→∞`.  It makes no unconditional subquadratic promise for bounded
cutoffs.  The original assumptions are explicit: known labelled leaf set,
binary unrooted tree, original real edge lengths at least one, exact answers
up to and including the cutoff, and undefined answers beyond it.  Unit-cost
real arithmetic is the source model; noisy-oracle and bit-complexity claims
are outside scope.

## Source proof audit

The finite ancestor-order encoding imposes standard tree properties, not the
desired covering or reconstruction conclusions.  The proof constructs the
first crossing edge by finite extrema, derives the branch bound, constructs
the gate as a deepest LCA, and establishes the same- and different-fiber
distance formulas.  The remaining graph interpretation, rerooting,
suppression, binary degree argument, tour bound, and operational cost model
are clearly identified in the manuscript as prose or background steps.
Likewise, the lower-bound source uses explicit recursive path-distance
formulas and proves oracle indistinguishability; the separate graph realization and
calculation of edge-depth are not represented as a general graph-library
theorem.

Concrete source refinements made during review include an explicit ring step
for distance to self, targeted meet-commutativity rewriting, the correct
division-inequality orientation for the packing estimate, and a transparent
type abbreviation for blob leaves.  The `exists_nat_gt`, `div_lt_iff₀`,
finite-extremum and finite-cardinality APIs were checked against Mathlib
source without running Lean.  No remaining mathematical or API defect was
identified in the inspected source; uncompiled elaboration remains a limit.

## Exact computational checks

`checks/verify.py` uses only Python's standard library and exact rational
arithmetic on literal weighted adjacency-list trees.  Reconstruction
functions receive truncated queries, not the source graph or full distance
table.  The actual run recorded in `checks/verification.json` passed:

- 326 complete recoveries, checked by every weighted edge split and leaf
  distance, with 48 cases at `τ=3g`;
- 930 arbitrary induced-center restrictions;
- 737 projection checks, including 267 tied minima;
- 59 singleton-cover augmentations and 414 singleton fibers;
- 18 literal quartet-blob trees through height five, with 32,382 checked
  distance formulas and six three-way truncated-table equalities.

The cases include unit and nonintegral weights, long edges, large radii, and
undefined oracle answers.  The checker uses transparent center-certificate
rescans and quadratic exact bucket insertion.  It verifies the geometric
algorithm on finite instances and does not claim to implement the optimized
asymptotic subroutines.  The arbitrary-size theorem rests on the proof, not
on these tests.

## Final interface and metadata review

The README was compared with the manuscript, actual algorithm and recorded
checker results.  Its threshold quantifiers, source credit, asymptotic
condition, slow-checker disclaimer and graph/formal boundaries agree.

The independent source reviewer checked all twelve Public/Challenge/Solution
signatures, their proof applications and instance arguments.  The Challenge
imports only Mathlib; the Solution imports the Public module.  No remaining
interface mismatch was identified.  The v0.4 metadata passed JSON Schema
validation, and its twelve alignment entries exactly match the comparator
target list and order.  Every entry explicitly says `proof-written-uncompiled`.
These are source and metadata checks, not executions of a formal proof checker.
