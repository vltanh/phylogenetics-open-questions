# Verification record

## Completed

- Independent mathematical review by the coordinating agent of both five-leaf contradictions, their inequality orientations, Gamma normalization and both shape orders.
- Source review of the Lean drafts against the manuscript, including the local Mathlib declarations `StrictConvexOn.secant_strict_mono_aux1`, `strictConvexOn_rpow`, `Real.strictMonoOn_rpow_Ici_of_exponent_pos`, `Real.rpow_def_of_pos`, and cancellation/division lemmas.
- `python3 checks/verify.py` passed: all 15 labeled five-leaf topologies; 8 source symmetries; forbidden orbit sizes 8 and 2; quartet-difference classes 1/4/8/2; 87,480 independent graph path identities, 21,870 four-point identities, 21,870 normalization identities, 256 exact rational rectangle specializations and 45 finite marginal identities.
- `python3 lean/scripts/sync_challenge.py --check` passed: 17 exact source/Challenge/Solution signatures, canonical definition block identical to `Defs.lean`.
- The proof library and Solution contain no proof holes or new axioms. Intentional holes occur only in the Challenge.

The exact finite tests check implementation, labels and algebra. They do not prove the analytic inequalities by sampling. The analytic argument is in the paper and Lean source.

## Not run

Lean elaboration/compilation, Lean kernel checking, the prepared axiom audit, Comparator and NanoDa. Therefore “proof supplied” in Palomar metadata means an uncompiled source-reviewed draft. No Palomar submission, acceptance, original-author endorsement, publication-priority guarantee or human peer review is claimed.

## Final packaging checks

- Rebuilt the five-page PDF from the final TeX and visually inspected all five rendered pages; no clipped text, overlapping elements or missing glyphs were found.
- Validated `formalization.yaml` against the official v0.4 JSON schema: zero errors.
- Re-ran the exact computations and all 17 canonical target/definition checks successfully.
- A final all-state GitHub PR search for this question ID found no overlapping prior PR.
- The deterministic archive and payload checksums are verified by `python3 checks/package.py --check`.

These checks do not change the uncompiled formal-verification status above.
