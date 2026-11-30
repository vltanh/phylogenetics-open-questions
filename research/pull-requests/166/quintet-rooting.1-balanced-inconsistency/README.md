# Quintet Rooting is inconsistent on every positive balanced quintet

**Status:** **Claimed (solved)** for `quintet-rooting.1` and its duplicate `qr-star.1`.

**Primary question:** `quintet-rooting.1` (Tabatabaee, Sarker and Warnow, 2022).
The duplicate consistency question `qr-star.1` supplies context and is not a second package.

For **every balanced five-taxon species tree with finite positive internal coalescent lengths**, the original published Quintet Rooting (QR) score is statistically inconsistent. With `m` independent true unrooted gene trees, the probability that a wrong caterpillar root has **strictly smaller** score than the true balanced root is at least

\[
\frac{q}{3}-\frac{4}{m\gamma^2},
\]

where `q>0` is an explicit gene-topology probability and `γ>0` is the minimum of five explicit gaps in the population probability order. For `m γ² q ≥ 24`, failure probability is at least `q/6`. The result is independent of tie-breaking. It also holds when the invariant penalty is multiplied by any fixed `λ≥1`.

The supplied unrooted species topology is correct. No branch-length boundary, estimated gene-tree error, missing taxon, or process beyond the MSC is used.

## Contribution and prior work

The [2022 QR paper](https://doi.org/10.1093/bioinformatics/btac224) conjectured consistency. The [2023 QR-STAR paper, §2.4](https://doi.org/10.1089/cmb.2023.0185) identified the balanced-versus-caterpillar failure mechanism and explicitly called its inconsistency argument informal. A limiting score tie does not itself prove inconsistency.

This draft supplies the missing finite argument for the full positive balanced parameter domain:

1. An exact empirical score comparison reduces a strict error to `2 |H| > |a−b|+|c−d|`.
2. Six permutations of four exchangeable topology counts cover the relevant nonconstant vectors.
3. A one-draw argument gives a positive cone probability at every sample size.
4. An exact finite moment calculation bounds departures from the population-order neighborhood.

The paper credits the original mechanism and the [ADR probability formulas](https://doi.org/10.1007/s00285-010-0355-7). The proposed advance is the rigorous all-parameter inconsistency theorem and its finite error bound; novelty remains subject to specialist review.

## Deliverables

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex): all numbered results have matching Lean targets.
- [Lean project](lean/QRInconsistency/Main.lean): score algebra, positive MSC profile, a literal finite iid categorical experiment, concentration, and failure of convergence to zero.
- [Independent Palomar Challenge](lean/palomar/QRInconsistency/Challenge.lean), [Solution](lean/palomar/QRInconsistency/Solution.lean), [comparator configuration](lean/palomar/QRInconsistency/comparator.json), and [official v0.4 metadata](lean/palomar/QRInconsistency/formalization.yaml).
- [Exact verification](checks/verify.py), [finite-experiment checks](checks/finite_experiment.py), [verification record](VERIFICATION.md), and [research ledger](RESEARCH.md).
- [Submission archive](submission.zip), [manifest](manifest.sha256), and [archive checksum](submission.zip.sha256).

The separate [asymptotic research note](docs/asymptotic-notes.md) derives a sharper proposed error limit, greater than 65.55% and arbitrarily close to one. Its CLT and Gaussian integration argument is **outside the paper and its formal claims**; it is retained for analytic follow-up. The supporting score and parameter-ratio algebra is included in the Lean draft.

## Verification status

The Lean proofs are **source-reviewed, uncompiled drafts**. No Lean elaboration, kernel check, executed axiom audit, Comparator, NanoDa, external submission, or acceptance is claimed. There are no source admissions or custom axioms in the proof library or Solution. Only the independent Challenge has intentional proof placeholders. The Challenge imports Mathlib alone and copies both canonical definition modules exactly; it does not import the solution library.

The original MSC-to-15-topology-law correspondence is cited background. It is independently checked by enumerating Kingman histories and suppressing roots; this package does not re-formalize the continuous-time MSC process. The actual statistical experiment in Lean is the finite product law with those explicit probabilities. It assumes no asymptotic error bound or score-separation conclusion.

## Reproduce

From this directory:

```sh
python3 checks/verify.py
python3 checks/finite_experiment.py
python3 checks/package.py --check
```

Rebuild the PDF with `latexmk -pdf paper.tex` in `docs/`. After source changes, `python3 checks/package.py` regenerates the independent interfaces and deterministic archive.

The following verification steps are prepared but were not run:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/QRInconsistency/comparator.json
```

Lean and Mathlib are pinned at `v4.37.0-rc1`; the manifest pins their dependency commits. The Palomar project path is `quintet-rooting.1-balanced-inconsistency/lean`. See [submission instructions](PALOMAR.md).

## Remaining questions

The universal consistency conjecture is refuted by this five-taxon class. This package does not classify QR on caterpillar or pseudo-caterpillar generating species trees or on larger trees with aggregated quintet scores. It makes no inconsistency claim about QR-STAR, whose shape penalty changes the objective.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex agents derived the finite argument, wrote the manuscript and Lean drafts, and checked the algebra, exact computations, and package correspondence. No person has reviewed the proof line by line. Apache-2.0; see [LICENSE](LICENSE).
