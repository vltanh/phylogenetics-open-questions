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
- Nine new formal targets bring the total to 39. The static interface/source audit passes with 367 Challenge lines and 16,341 bytes.
- The coordinating agent reviewed the triple construction and logarithmic inversion. Final source review includes the prescribed-length transfer and confidence corollaries; no compilation is requested or claimed.

## Pending by design

Lean compilation/elaboration, Lean kernel replay, runtime `#print axioms` execution, Palomar Comparator, NanoDa, independent human review, and external submission. The static scanner cannot certify Lean type correctness.

## Standard model interfaces

The manuscript and proof draft rely on the published Kingman clade/split probabilities, Mehta et al.'s species-clade lower envelope, label exchangeability, exponential waiting laws, root coalescent independence and sampling consistency. The central-binomial asymptotic is standard background. These facts are identified in the manuscript; the current project does not claim to re-formalize a continuous-time MSC process.

The positive-length construction additionally uses standard independence of disjoint species populations, rate-one pair mergers, and uniform choice of the first pair among three lineages. The independent finite-bit experiment and split incompatibility are proved in source; the paper's explicit MSC tree realization is outside that finite-law formal model. The positive-`f` absorption floor used for the matching upper order is credited to the existing literature.
