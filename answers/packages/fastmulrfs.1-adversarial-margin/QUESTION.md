# Question selection and checkpoint

- **Catalogue ID:** `fastmulrfs.1`.
- **Source:** Molloy and Warnow (2020), FastMulRFS, DOI 10.1093/bioinformatics/btaa444, Conjecture 7, Section 3, p. i61.
- **Question:** Establish consistency when adversarial GDL occurs with sufficiently low probability.
- **Prior-work exclusion:** No FastMulRFS attempt was found in the repository's current directories or the inspected PR descriptions. Earlier GDL work in PRs #21, #40, #45, #69, #79, and #83 concerns different questions and was excluded.
- **Why this candidate:** A six-year-old explicit statistical conjecture concerning a practical estimator, with a finite objective and a clear probability target. Older reconciliation questions were examined in parallel; this candidate offered a short uniform argument affecting all taxa and all family sizes.

## Established

A dimension-free adversarial score bound; full-family and splitwise deterministic certificates; finite independent nonidentical error products; IID actual-estimator consistency for `p>q`; exact optimal categorical exponential factor; actual GDL-history sharpness examples; and a duplication-only obstruction to unrestricted nonidentical consistency from mere positive per-gene information.

The continuation adds the explicit branch-specific birth–death region `U+V+J−I>1`, computed by a linear arithmetic traversal. It allows hidden edge events, unrestricted terminal copies, and usual family ascertainment, and contains neighborhoods of both rate axes.

The further continuation gives a **Claimed** parametric counterexample to any absolute positive adverse-probability threshold. On one fixed seven-taxon tree, a family of IID edge-dependent birth–death models has a strictly larger expected RF score for a concrete rival, positive complete-rival witness probability, and adverse probability at most `324/C³+4/C⁶` after empty-family filtering. The latter tends to zero. The probability of selecting the true tree tends to zero for every `C≥10000`.

The mechanism is exact YHK six-tip split bias after singleton-copy thinning. The finite-law proof derives the score gap from literal split counts and exchangeable marginal cancellation, then controls defects by an exact geometric PGF. The paper separately establishes the continuous-time realization from classical branching and YHK sampling results; the Lean statements expose those pushforward identities as the explicit `SingletonYHKContract`.

## Remaining open

General globally homogeneous birth–death consistency outside the explicit sufficient rate region; sharper signal-relative thresholds under the source's unquantified wording; sharp parameter-space boundaries; and useful positive certificates from incomplete families. The low-adverse counterexample uses edge-dependent rates and ordinary empty-family filtering. No vanishing adverse bound is claimed after conditioning on complete coverage or at least four represented species. No claim is made about ILS, transfer, or biased gene-tree estimation as biological generative models.

## Current status

**Partial answer.** The margin is for independent identically distributed families with a specified observation law. The seven-taxon comparison requires the explicit singleton family contract and optimizer guarantees. Conditioning on retention requires positive mass. The split marginals yield a score difference with positive drift toward the rival despite arbitrarily small adverse mass. Rejected families have zero score difference, and the lower bound on the retained mass controls the conditional adverse probability. The transfer from a biological process requires the stated contract.
