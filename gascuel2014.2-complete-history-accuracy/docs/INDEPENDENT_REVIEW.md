# Independent mathematical and source review

Review date: 29 November 2026 (America/Chicago).

**Outcome:** the coordinating agent and an independently assigned agent found
no mathematical blocker in the stated homogeneous binary result. This is AI
mathematical/source review, not independent human peer review, Lean elaboration,
or kernel verification.

## Model and proof chain

The reviewers inspected the definitions and proofs in `Defs`, `Fitch`,
`Enumeration`, `Exact`, `Edges`, `Asymptotics`, `ClosedForm`, `Limits`, and `Main`.
The independent agent separately reviewed the core assignment, counting, edge,
and finite-bound modules. The coordinating agent also reviewed the closed form,
analytic limits, changing-tree wrappers, implementation, and manuscript.

- The observation type includes every leaf state. The hidden assignment type
  includes every internal vertex, including the degree-two root. The model is
  the transition-product mass with uniform root prior. Its generative
  normalization is explained in the paper; a separate probability-measure
  construction is not formalized.
- The Fitch lower bound applies to every actual compatible vertex assignment.
  A second induction constructs an attaining assignment for every allowed
  root state. Thus the MAP bridge does not assume Fitch optimality.
- Whole-assignment success is the sum, over observations, of one selected
  assignment's joint mass. Summing the maximum mass gives the correct Bayes
  value. Multiplying by the number of tied optimizers would be incorrect;
  the source does not do that. Randomized vertex decoders cannot improve
  this value.
- The weighted three-set histogram is derived by finite summation. Its
  two-coordinate product is associative, so every binary tree with the same
  leaf count has the same score polynomial. Scaling gives exactly
  `P1 = 1`, `P2 = 1-p`, and
  `Pn = (1-p)^2 P(n-1) + 2p(1-p)^3 P(n-2)`.
- With observed leaves fixed, the complete vector of Boolean endpoint
  disagreements determines all internal states. The source proves this
  injectivity directly, then transfers the optimal value to complete
  edge-record recovery. This concerns endpoint disagreements, not hidden
  substitution-event counts or times along continuous edges.
- The recurrence sandwich, global quadratic root gap, and finite logarithmic
  error estimate use the actual recurrence. Independent expansion confirms
  `R(p) = 1 - 5p^2 + 16p^3 - 64p^4 + O(p^5)`; the sharp coefficient is five.
  This expansion is a cross-check, not a premise of the exact proof.
- The limit modules prove the finite critical window, both zero/one converse
  criteria, and their transfer to arbitrary changing tree shapes. The finite
  window wrapper derives `p -> 0` from a finite limit of `(n+1)p^2`; it does
  not leave that implication as an unstated premise.
- Exact rational matrix powering implements the recurrence in logarithmically
  many arithmetic operations. The paper explicitly distinguishes this from a
  bit-complexity bound. Python-to-Lean executable refinement is not claimed.

## Literature and duplicate-work checks

The coordinating agent independently read the relevant source material from
Steel (1993), Section 7/Theorem 7.1; Steel–Penny (2005), pages 170–174; and the
2026 Boyko–Gontjes–Snitkin–Smith article. The first source already contains the
binary score enumeration and topology invariance. The second already gives a
sufficient rare-change scale in its unrooted/reference-leaf convention. The
third concerns joint ancestral uncertainty and empirical recovery, rather than
the exact homogeneous-law theorem proved here. The manuscript credits these
ingredients and the earlier Goldman/Steel–Penny likelihood equivalence.

At the final prepublication recheck, all-state PR search for `gascuel2014`
returned no result. Broader searches returned these distinct workstreams:

| Query | PRs inspected or distinguished |
| --- | --- |
| `complete ancestral` | #229, #142, #21, #124 |
| `complete history` | #53, #345, #40, #127, #271, #125, #438, #319 |

The nearest package, #127 (`maddison1995.1`), concerns laws for compatible
endpoint pairs and score distributions, rather than the optimal probability
of simultaneously recovering every hidden vertex or every edge indicator.
The refreshed reachable path-history search for `*gascuel2014*` was empty
before this package's first commit. These are documented searches, not an
absolute guarantee of publication priority or of absence from inaccessible
history.

## Verification boundary

The independent enumerator starts from complete vertex histories and does not
use Fitch scores. Its recorded checks cover 48 unordered rooted shapes through
eight leaves, 857,898 complete assignments, and 336 exact comparisons at seven
rational parameter values. Separate algorithm and polynomial checks are
recorded in the package verification files.

The reviewers found no remaining mathematical discrepancy between the stated
results and the Lean draft. Selected Mathlib APIs were checked against the
pinned source. **Lean compilation and kernel checking have not been run.**
Elaboration or proof-engineering defects may remain; no executed axiom report,
Comparator result, NanoDa result, Palomar submission, or acceptance is asserted.

The catalogue question remains **Partial**. The complete characterization is
claimed for the homogeneous symmetric binary model with uniform root prior
and all leaves observed. Heterogeneous channels, larger alphabets, selected-edge
losses, uncertain topology or parameters, and event-path histories remain open
within this project.
