# Review record

Date: 29 November 2026. Status: **Partial; source-reviewed, uncompiled**.

The research agent and an independent parent agent reviewed the mathematics and
Lean source. The reviewer independently confirmed the two-term resolved and
unresolved triple formulas; gain balance; the complete and anchored shape
criteria; the five-leaf counterexample; the padded coefficient-one rows; and the
calibration dimension/basis argument. The reviewer checked the literal finite
hierarchy and arbitrary-anchor cut additions and agreed that they close the
earlier numerical-vector-only formalization gap.

The main source review checked that forest propagation follows actual observed
rows and decreasing depth, that reverse traversal uses the nonzero coefficient,
that both directions of injectivity are proved, and that the calibration theorem
remains an explicit hypothesis. Source signature and package checks are recorded
by executable scripts. No human review, Lean elaboration, kernel audit,
Comparator run, NanoDa run, or Palomar submission is asserted.

The mathematical and Lean boundaries are enumerated in FORMAL_ALIGNMENT.md.
The standard gain-graph and greedy algebra is explicitly credited. The literature
and repository audit supports a novelty claim but cannot establish absolute
absence of prior work. The original all-order/all-lasso question remains open
beyond the results stated in the paper.

## Final boundary precision review

An independent final review identified that the single-anchor phrase about
one-dimensional height ambiguity needed a linear/unrestricted qualification.
The corollary, abstract, reconstruction discussion, README, PR text and metadata
now distinguish the linear kernel/unrestricted affine fiber from its intersection
with the proper nonnegative height constraints. The global lasso criterion and
all Lean theorem signatures are unchanged. A supplied five-leaf example has a
one-dimensional kernel but a singleton feasible fiber because two zero-height
cherries impose opposing inequalities. The actual subtree values, kernel and
signs are checked exactly in `check_boundary.py`. At a strictly positive-edge
feasible point, the local feasible dimension equals the kernel dimension.
