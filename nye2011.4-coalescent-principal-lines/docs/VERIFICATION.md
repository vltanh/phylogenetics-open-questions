# Verification record

**Question:** `nye2011.4`

**Result status:** Partial research result

**Review date:** 29 November 2026 (America/Chicago)

**Lean status:** source-reviewed, uncompiled proof draft

This record distinguishes mathematical source review, executable checks, and proof-checker acceptance. The first two provide evidence about the draft; they do not establish Lean elaboration or kernel acceptance.

## Completed source review

Independent research agents reviewed the paper arguments and all **66 formal targets**: 47 algebra targets, five model-parameter targets, and 14 sampling targets. The reviews checked the following points against the actual definitions and proof bodies:

- The normalized finite-sample objective is derived from signed metric projection coordinates and includes the anchor contribution from observations on the omitted ray. Recentring uses those same coordinates.
- The moment table, strict-majority convention, conditional mean anchor, critical score jump, covariance constants, and star-case decomposition agree with the displayed calculations.
- The vector limit invokes Mathlib's actual scalar iid central limit theorem and Cramér–Wold theorem. Gaussian scalar projection laws specify the candidate limit; no vector convergence conclusion is assumed.
- Folded and three-way limits use continuous mapping. The two-atom result uses actual integrals, weak convergence, and transport of an almost-sure approximation through convergence in measure.
- The bootstrap statements prove the stated CDF and remainder transport implications. They do not claim to establish the model-specific conditional bootstrap CLT from scratch.

Relevant Mathlib declarations were inspected at the pinned source commit, including finite sums, independence and identical-distribution composition, the scalar CLT, Cramér–Wold, continuous mapping, integral identities, convergence-in-measure transport, and exponential/logarithmic identities. A nonexistent probability-mass lemma name was corrected to `probReal_univ`; the stochastic remainder description was corrected to `o_P(1)`.

These are independent AI source reviews. No human line-by-line proof review is claimed. The exact formal interfaces and the mathematical steps outside Lean are listed in [FORMAL_SCOPE.md](FORMAL_SCOPE.md) and in the manuscript's formal-correspondence section.

## Completed executable checks

The reproducible checks are in [checks/verify.py](../checks/verify.py), using the reference implementation [checks/model.py](../checks/model.py).

| Check | Completed cases | Arithmetic and meaning |
| --- | ---: | --- |
| Direct metric-score comparison | 720 | Exact fractions; 240 finite samples across the native parallel, recentred, and internal-residual objectives |
| Symmetrized moment checks | 960 | Exact fractions; all-three-ray symmetry and each designated concordant-ray choice |
| Finite bootstrap law enumeration | 18 | Exact probabilities; exhaustive size-three resamples for the supplied fixtures and objectives, including fair handling of ties |
| Coalescent density integration | 25 | Floating-point Simpson integration, split at the density's nonsmooth point; five internodes and moment orders zero through four |
| Positive variance parameter checks | 7 | Floating-point checks at the seven stated parameter values |
| Adaptive selector examples | 2 | Checks of the all-three and discordant-pair branches |
| Invalid-radius rejections | 2 | Source-facing input contracts reject zero or negative radii |

The executable also checks the critical score jump, the exact critical-null mass allocation, and the centering used by the symmetrized bootstrap. The density comparisons use relative and absolute tolerances of `2e-8`; they are numerical consistency checks, not formal integration proofs. The finite bootstrap enumerations and adaptive examples do not establish asymptotic bootstrap validity. Those arguments are in the paper and have the formal boundary described above.

Run the checks from the question directory:

```sh
python3 checks/verify.py
```

## Final source, metadata, archive, and PDF checks

- **Source synchronization and schema validation:** passed `python3 checks/package.py --check` after independent Challenge/Solution generation; all 66 signatures, definitions, metadata, and dependency pins match.
- **Archive and source manifests:** final bundle generation and ZIP integrity check passed. All source entries and the archive digest match `SHA256SUMS` and `ARCHIVE_SHA256`.
- **PDF quality assurance:** the nine-page manuscript built successfully in two TeX passes without overfull or underfull warnings. All nine rendered pages were visually inspected by two research agents, covering equations, tables, margins, and page breaks; no clipping or overlap was found.

The package script checks literal generated definitions and all 66 target signatures, scans the non-Challenge Lean files for proof holes and disallowed source shortcuts, validates the v0.4 metadata against the bundled schema, and checks the project/Mathlib manifest. These are static checks, not Lean execution. The Challenge intentionally contains statement placeholders; the library and standalone Solution contain complete proof source.

## Pinned environment and pending proof-checker work

The project pins:

- Lean: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- The remaining dependency revisions: `lean/lake-manifest.json`.

The following have **not** been performed: Lean elaboration or compilation, kernel replay, execution of the axiom-report script, Comparator/NanoDa execution, human proof review, and external Palomar registration or acceptance. The allowed axiom list is the intended standard envelope—`propext`, `Quot.sound`, and `Classical.choice`—rather than a completed runtime dependency audit.

The source hypothesis boundaries are substantive: MSC density integration, the metric/product interpretation, Gaussian-law construction and independence from zero covariance, strong laws, the particular ratio and recentering remainders, the conditional bootstrap CLT, majority-count limit arguments, recurrence, and adaptive-selector asymptotics remain explicitly identified paper-level steps. No fully mechanized MSC or bootstrap implementation is asserted.
