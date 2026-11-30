# Verification record

## Completed

- Mathematical review of the complete paper and explicit constants by the coordinating agent.
- Independent agent review of mathematical scope and Lean source/API use against pinned Mathlib sources; final fixes recorded in source.
- Exact Python checks in `checks/results.json`:
  - 11,463 literal rooted labeled Kingman topologies through seven taxa.
  - 731,778 tree-clade compatibility comparisons.
  - 238 clade and 94 unrooted split probability identities.
  - Seven nontrivial exchangeable collision cases.
  - 297 exact clade-floor minimizations through 300 taxa.
  - 33,540 coalescent-generator certificates.
  - 5,752 central-window coefficient certificates.
  - 33 complete iid missing-set laws with arbitrary within-locus target dependence.
  - 21 exact rational CLI guarantee checks at two decimal precisions.
  - A rejected unrooted-star-minimum shortcut counterexample.
- Static Challenge/Solution target equality, copied-definition equality, module headers, source size limits, and admission/custom-axiom scans.

## Positive-length strengthening

- `checks/blocker_checks.py` passes 120 literally enumerated independent-bit-array laws, including zero loci/blocks and endpoint probabilities.
- It checks 288 exact rational protected-triple event laws and 70,674 wrong-pair exclusions on literal labeled gene trees through seven taxa.
- This earlier strengthening added nine formal targets. The current total, including the closure pass, is recorded below.
- The coordinating agent reviewed the triple construction and logarithmic inversion. Final source review includes the prescribed-length transfer and confidence corollaries; no compilation is requested or claimed.

## Joint-scale closure

**Mathematical result: Claimed. Lean status: source-reviewed, uncompiled.**

- The coordinating agent and an independent algorithm agent reviewed the finite balanced-block construction, all constants, and the few-block logarithmic estimate. The rooted half-block monophyly event is distinguished from an isolated block's unrooted split event.
- `checks/joint_scale_checks.py` passes **65,736 exact checks**: 13 literal balanced population budgets; 42 exact Kingman transition rows; 119 survivor monophyly bounds; four actual balanced merger-moment laws; 12,528 lineage-count/binomial bounds; 53,012 irreversible mixed-clade exclusions on literal genealogies; 15 rooted escape laws; and three finite absorption products.
- It also passes **96 numerical scalar cross-checks** at 100-digit precision, covering escape envelopes and confidence/logarithm bounds from two blocks to many blocks. These are not certified interval proofs.
- The new module `Balanced.lean` adds 15 targets, for **54** in total. The static audit passes with **469 Challenge lines / 21,128 bytes**, identical shared definitions and target signatures, and no proof-library/Solution admissions or custom axiom declarations.
- Metadata schema v0.4 and exact target alignment pass. Updated PDF, publication receipt and deterministic archive are handled by the coordinating integration step.

## Pending by design

Lean compilation/elaboration, Lean kernel replay, runtime `#print axioms` execution, Palomar Comparator, NanoDa, independent human review, and external submission. The static scanner cannot certify Lean type correctness.

## Standard model interfaces

The manuscript and proof draft rely on the published Kingman clade/split probabilities, Mehta et al.'s species-clade lower envelope, label exchangeability, exponential waiting laws, root coalescent independence and sampling consistency. The central-binomial asymptotic is standard background. These facts are identified in the manuscript; the current project does not claim to re-formalize a continuous-time MSC process.

The positive-length construction additionally uses standard independence of disjoint species populations, rate-one pair mergers, and uniform choice of the first pair among three lineages. The independent finite-bit experiment and split incompatibility are proved in source; the paper's explicit MSC tree realization is outside that finite-law formal model. The positive-`f` absorption floor used for the matching upper order is credited to the existing literature.

The joint extension additionally uses the standard Poisson uniformization construction and Poisson exponential-moment identity. The finite-law Lean tail theorem explicitly assumes the resulting moment bound and derives the rare-event estimate; it does not assume the desired cover lower bound. The deterministic rate budget, literal incompatible-clade witness, Kingman clade formula inequality, finite block experiment, and logarithmic/scale algebra are formal targets. The continuous first-mixed-merger realization, finite/infinite waiting-time probability representation, largest-dyadic-size selection, and the published ASTRAL* theorem are manuscript/model bridges. The independent waiting-factor and factorial lower bounds are proved in Lean source; no probability-space construction is claimed.

## Final joint-scale integration

The coordinating agent independently reproduced all 65,736 exact and 96 numerical joint-scale checks and the 54-target source audit, and validated the v0.4 metadata schema. Independent review covered the full balanced construction and new Lean module; it fixed a binomial-symmetry orientation and clarified that only the first h units of a stem of length at least h are protected, allowing arbitrary ultrametric connector shapes. The 11-page PDF was built twice and every rendered page inspected; a long inline inequality was moved to display math and the affected pages reinspected. No overfull boxes or unresolved references remain. The final PDF hash and review scope are in `checks/integration-verification.json`. Lean, kernel, Comparator and external submission were not run.
