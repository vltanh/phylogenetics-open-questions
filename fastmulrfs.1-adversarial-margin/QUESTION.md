# Question selection and checkpoint

- **Catalogue ID:** `fastmulrfs.1`.
- **Source:** Molloy and Warnow (2020), FastMulRFS, DOI 10.1093/bioinformatics/btaa444, Conjecture 7, Section 3, p. i61.
- **Question:** Establish consistency when adversarial GDL occurs with sufficiently low probability.
- **Prior-work exclusion:** No FastMulRFS attempt was found in the repository's current directories or the inspected PR descriptions. Earlier GDL work in PRs #21, #40, #45, #69, #79, and #83 concerns different questions and was excluded.
- **Why this candidate:** A six-year-old explicit statistical conjecture concerning a practical estimator, with a finite objective and a clear probability target. Older reconciliation questions were examined in parallel; this candidate offered a short uniform argument affecting all taxa and all family sizes.

## Established

A dimension-free adversarial score bound; full-family and splitwise deterministic certificates; finite independent nonidentical error products; IID actual-estimator consistency for `p>q`; exact optimal categorical exponential factor; actual GDL-history sharpness examples; and a duplication-only obstruction to unrestricted nonidentical consistency from mere positive per-gene information.

The continuation adds the explicit branch-specific birth–death region `U+V+J−I>1`, computed by a linear arithmetic traversal. It allows hidden edge events, unrestricted terminal copies, and usual family ascertainment, and contains neighborhoods of both rate axes.

## Remaining open

General homogeneous birth–death consistency outside the explicit sufficient rate region, sharp parameter-space boundaries, and tighter bounds using incomplete families as informative witnesses. No claim is made about ILS, transfer, or biased gene-tree estimation as biological generative models. Their compressed data would still obey the algebraic score bound, but statistical claims require the stated probability assumptions.

## Current status

Partial answer to the broad intended conjecture with a corrected generic-model boundary. Source-reviewed paper/Lean draft, one directory, standalone Palomar package, pending compilation and specialist review. No catalogue entry is marked published-solved or kernel-verified.
