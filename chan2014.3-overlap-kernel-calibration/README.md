# Partial: exact calibration of overlapping mismatch profiles

**Catalogue question:** `chan2014.3`, Alignment-free tree inference, Chan et al. (2014).
**Status:** **Partial**. This package gives exact population calibration under a stated substitution model. It does not settle the full question, and it does not claim consistency from one increasingly long sequence pair.

## Result

For fixed features of overlapping DNA words, under independent uniform ancestral sites and symmetric equal-input substitution with correlation parameter `rho`, the expected squared feature-profile distance is

\[
\mathcal D(\rho)=2\sum_{j=1}^{k}A_j(1-\rho^j),\qquad A_j\ge0.
\]

The coefficients are obtained by pooling translated local Fourier coefficients. The argument starts from the literal finite sequence distribution and overlapping windows. It does not assume independent windows or postulate the displayed spectral identity.

For the Hamming-ball mismatch profiles used in Chan et al.'s supplementary note, with radius `r`, word length `k`, and `N = L-k+1` windows,

\[
A_j=\frac{N}{4^k}\binom{k}{j}3^j\Lambda_{k,r}(j)^2,
\quad
\Lambda_{k,r}(j)=\sum_{d=0}^{r}\sum_{s=0}^{d}(-1)^s3^{d-s}
\binom{j}{s}\binom{k-j}{d-s}.
\]

The calibration is strictly decreasing for **every `r < k`**. At `r = k`, all features are constant and the signal vanishes. The exact linear coefficient is

\[
A_1=\frac{3Nk}{4^k}\left(3^r\binom{k-1}{r}\right)^2>0.
\]

This gives a unique population inverse, rational bisection brackets, and the deterministic error bound

\[
|\rho-\sigma|\le\frac{|\mathcal D(\rho)-\mathcal D(\sigma)|}{2A_1}.
\]

The observed statistic uses the three original kernel scores: `D = Sxx + Syy - 2 Sxy`. This package does not identify the expectation of Chan's nonlinear logarithmic normalization with a logarithm of expected scores.

## Prior work and novelty boundary

The broad question is **partly answered in the literature**. Allman–Rhodes–Sullivant (2017) already give ordinary word-count population corrections, including the radius-zero case here. Fourier noise stability and the Hamming-ball mismatch feature itself are classical. The proposed extension is the explicit finite-overlap coefficient construction and its specialization to all mismatch radii, with exact inversion and a usable rational prototype. The search found no earlier source establishing this particular combination; this is a scoped novelty assessment, not a guarantee of priority.

Fan–Legried–Roch (2022) prove a fixed-`k` global-count consistency obstruction under a two-state model. Population inversion here does not evade that obstruction. The paper discusses this distinction explicitly. Details, primary sources, repository exclusions, and search queries are in [docs/SOURCES.md](docs/SOURCES.md).

## Files

| Path | Purpose |
|---|---|
| `docs/paper.pdf`, `docs/paper.tex` | Six-page paper and source, with statement-to-Lean map |
| `docs/SOURCES.md` | Repository and primary-literature audit |
| `docs/FORMALIZATION.md` | Exact scope, theorem map, review and execution boundary |
| `docs/verification.json` | Executed checks and explicit checks not run |
| `software/calibrate.py` | Standard-library exact rational prototype |
| `checks/verify.py` | Independent literal-profile/Fourier and inversion checks |
| `checks/independent_literal.py` | Separately written finite sequence-pair enumeration |
| `lean/KernelCalibration/` | Mathematical proof source, from literal model to calibration |
| `lean/palomar/KernelCalibration/` | Independent Challenge, Solution, Comparator config, v0.4 metadata |
| `lean/scripts/` | Interface synchronization and pending axiom-audit commands |
| `submission.zip`, `submission.sha256` | Reproducible package and checksum |

## Run the prototype

Python 3.10 or later suffices for the prototype and primary checks. NumPy is used only by the independent large enumeration. PyYAML and jsonschema are used only by metadata validation.

```sh
python3 software/calibrate.py --k 3 --radius 1 --length 100 --moment 33075/32 --iterations 20
python3 software/calibrate.py --k 3 --radius 1 --x ACGTACGT --y ACGTTCGA
python3 checks/verify.py
python3 checks/independent_literal.py
python3 lean/scripts/sync_challenge_defs.py
python3 checks/validate_metadata.py
python3 checks/build_submission.py --check
```

The first example supplies the exact population moment at `rho = 1/2`. Its returned rational interval contains `1/2` and has width `2^-20`. `--moment` also accepts a measured or averaged statistic; the program cannot infer that an empirical moment concentrates merely because its value is in range. It reports an out-of-range diagnostic rather than silently clipping, and reports no signal for the full-radius feature. Jukes–Cantor distance endpoints, `-3/4 log(rho)`, are approximate floating-point values; the `rho` endpoints remain exact rationals.

For other fixed feature tables, import `feature_coefficients(table, k, windows)` from the prototype. Rows follow lexicographic DNA word order, with bases `A,C,G,T` represented by `0,1,2,3`. The implementation handles signed and vector features and computes overlap corrections without looping over sequence length after the local transform. Arithmetic-operation bounds and the limits of this implementation appear in the paper.

## Verification status

The mathematical arguments and Lean source were reviewed by agents. Exact checks passed for 18 general feature tables, 139 mismatch eigenvalue settings, 126 inversion brackets, and 26 overlap examples. A separately written check verified 125 rational expectation identities using 628,000 literal sequence pairs across feature settings.

**Lean compilation, kernel checking, Comparator and NanoDa were not run.** This is a source-reviewed Lean proof draft, with zero admission or custom-axiom tokens in the development and Solution. The independent Challenge deliberately contains 31 theorem placeholders. These source checks do not certify elaboration, kernel acceptance, or inferred axiom dependencies. The future executable audit is `lean/scripts/Audit.lean`.

The project pins Lean `v4.37.0-rc1` and the reference layout's Mathlib revision. Canonical definitions are copied verbatim into a Challenge importing only Mathlib; the Solution imports the library and repeats the same theorem statements. The paper-to-interface map covers every numbered mathematical result. Python dictionary refinement, runtime bounds and the floating-point logarithm are implementation-level claims, not proved program refinements.

## Palomar coordinates

For the repository checkout or extracted archive:

```text
project_path: chan2014.3-overlap-kernel-calibration/lean
metadata: palomar/KernelCalibration/formalization.yaml
challenge_module: KernelCalibration.Challenge
solution_module: KernelCalibration.Solution
comparator_config: palomar/KernelCalibration/comparator.json
```

The archive includes the paper, sources, pinned manifest, exact checks, schema snapshot and metadata. `checks/build_submission.py` rebuilds it deterministically; `--check` checks exact archive bytes and every archived source byte. Preparation does not mean Palomar submission, acceptance, or successful kernel verification. A later environment can run `lake build` and the documented Comparator configuration; that execution is deliberately recorded as pending here.

## Remaining question

This partial result leaves indels, nonuniform/unknown models, rate heterogeneity, weights fitted on the same data, the original nonlinear normalization, practical variance control, suitable block choice and topology guarantees open. It also makes no claim that increasing the mismatch radius improves empirical reconstruction. Independent homologous replicates can supply repeated observations, but no replicate sample-complexity theorem is claimed.

The-Anh Vu-Le supplied the research direction. AI agents produced the argument, source, manuscript and computations; no human line-by-line review or endorsement by the cited authors is claimed. Licensed under Apache-2.0, matching the repository.
