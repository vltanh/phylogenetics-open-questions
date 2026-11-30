# Verification record

Date: 2026-11-29. This records source and computational review, not Lean kernel verification.

## Mathematical review

The score comparison was derived independently and checked against the original normalized unordered-pair cost. The finite probability proof uses six permutations of the actual middle-category labels, a conditional last-draw inequality, and an exact second-moment induction. The order-failure constant is the conservative value four proved by the supplied pointwise energy bound.

The finite-experiment module was written and mathematically reviewed independently from the score/profile modules. Cross-review checked the six-cone cover, mass-preserving permutations, positive branch factors, ordinary-score reduction, exact finite categorical experiment, and paper correspondence.

## Executed checks

`checks/verify.py` passed:

- 27 exact rational MSC models; independent Kingman merger histories generate all 105 rooted gene topologies and the 15 unrooted topology probabilities.
- 1,296 strict local order cells; fully expanded Hasse scores agree with the derived differences for three invariant weights and both inequality-denominator conventions.
- All seven candidate roots: the population zero-cost set is exactly the true balanced root and its two relevant caterpillars at every checked model.
- Exact contrast covariance, the explicit unbounded-ratio parameter family, and a rational empirical vector with a strictly better wrong root.

`checks/finite_experiment.py` checks the six-assignment cone cover, final-draw inequalities, and finite iid identities separately. Its printed counts are the authoritative execution record for that script.

`checks/package.py --check` verifies:

- 23 identical Challenge/Solution interfaces, derived from the proof-library statements.
- Byte-identical copies of both canonical definition modules in the independent Challenge.
- No source admissions, unsafe declarations, or custom axioms outside the intentional Challenge holes.
- Archive membership, source bytes, manifest hashes, and the archive checksum.

The PDF was built with LaTeX and all pages were rendered and visually reviewed. The official v0.4 metadata schema was used for validation.

## Not executed

Lean compilation or elaboration, runtime axiom audit, Lean kernel or NanoDa verification, Comparator, and external Palomar submission were not run. The requested no-compilation workflow is preserved; source checks cannot substitute for those verifier runs.

## Exact scope

The main paper's numbered statements match the Lean draft. The continuous-time MSC-to-topology-law theorem is cited published input, independently checked by exact merger-history enumeration. The optional Gaussian asymptotic analysis is a separate research note with its own explicit formalization boundary.
