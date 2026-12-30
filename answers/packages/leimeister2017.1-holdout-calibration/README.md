# Two reserved positions for filtered spaced-word calibration

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

Positive retained signal and unequal laws ensure a nonzero singleton anchor. Identical laws, one probe and selector leakage have explicit obstructions. The result addresses bias in a homogeneous model with known or recoverable product background. Overlapping matches in real data can violate the assumptions.

**Status: Partial** for `leimeister2017.1`.

The [paper](docs/paper.pdf) and [source](docs/paper.tex) give an exact population calibration for a modified FSWM procedure. Two positions are reserved from the entire selection mechanism. Conditional on a homogeneous latent class, their ordered letter pairs are independent. With known background law `Q`, the complete homologous pair law `P` and the retained homology fraction are identifiable whenever `P ≠ Q` and some homology survives selection.

This covers arbitrary finite alphabets and nonuniform/asymmetric pair laws. A stronger result removes the need to supply background compositions when the background is a product law and both latent classes have the same letter marginals: the observed probe table determines those marginals and therefore `Q`. It does not require perfect classification of homologous versus background candidates. The practical modification is a collector that separates exact seeds, score positions, and two reserved probes; an exact rational estimator then uses their joint counts.

## Results

Let `m_E` be the retained marginal probability of event `E`, `c_EA` its cross-probe joint probability with anchor event `A`, and `q_A = Q(A)`. If `m_A ≠ q_A`, then

\[
P(E)=\frac{c_{EA}-q_A m_E}{m_A-q_A},\qquad
\lambda=\frac{(m_A-q_A)^2}{c_{AA}-2q_A m_A+q_A^2}.
\]

The proofs derive these moments from a literal finite selection/product law. A singleton anchor is observable exactly where the homologous and background laws differ. Identical observed joint laws therefore imply identical `P` and selected fraction `λ`.

| Result | Scope |
|---|---|
| Selection factorization | Any randomized selector on a separate finite variable; literal iid word-product bridge included. |
| Full-law recovery | Any finite alphabet, known `Q`, one homogeneous signal law, two reserved observations. |
| Unknown compositions | Product background inferred from observed row/column margins when both latent classes share them. |
| Perturbation certificate | Explicit error bound from marginal/joint observation errors and the observed anchor contrast. |
| Sharp one-probe failure | Two distinct signal laws/fractions give exactly the same full DNA-pair marginal. |
| Selector-leakage failure | A literal Bernoulli experiment gives the impossible calibrated value `3/2` when the selector inspects both probes. |

The finite mixture algebra is elementary established background. The proposed contribution is its precise integration with a modified filtered spaced-word protocol and its proof/implementation boundary. The [source audit](docs/SOURCES.md) credits genomic match-mixture methods, grouped-sample identifiability, and later SpaM work; it does not certify historical novelty.

## Run the reference procedure

Python 3 with the standard library is sufficient for the collector, estimator and exact mathematical checks.

```bash
python3 checks/collect.py examples/left.fasta examples/right.fasta --pattern '1111000000??' > /tmp/holdout-counts.json
python3 checks/calibrate.py /tmp/holdout-counts.json --anchor match
python3 checks/calibrate.py examples/population_counts.json --anchor match
python3 checks/calibrate.py examples/population_counts.json --anchor match --infer-product-background
```

Pattern `1` positions must match exactly, `0` positions use the original paper's nucleotide score matrix, and exactly two `?` positions are reserved. Acceptance requires score strictly greater than the chosen threshold. The collector indexes candidate windows by seed and does **not** perform FSWM's original greedy occurrence assignment. It accepts only A/C/G/T FASTA records. Its worst-case candidate count remains quadratic.

The synthetic FASTA example demonstrates the actual pipeline; it is not an accuracy benchmark. `population_counts.json` contains integer-scaled exact population masses for signal match probability `3/4`, background match probability `1/4`, and selected homology fraction `1/3`. It is not an iid sample. The corresponding output recovers those values exactly.

For another known finite background, supply its probability vector in the histogram JSON and choose a fixed comma-separated anchor event. `--anchor auto` selects the singleton with largest observed contrast. Outputs include raw rational estimates, physical-probability checks, marginal-disagreement diagnostics and, for DNA, the conditional JC distance. Invalid estimates are reported without silent clipping.

For DNA, `--infer-product-background` derives the background from first-probe letter marginals. It requires the same letter marginals in the homologous and background classes. The two sequences may have different nonuniform compositions; class-specific composition differences invalidate this mode. Its optional iid radius includes the additional composition-estimation error.

An optional `--iid-confidence DELTA` computes a conservative Hoeffding/union-bound moment radius and the proved deterministic conversion. It assumes independent retained records, the stated homogeneous product model, and either a provided known background or the valid common-margin product-background model. **It is not a justified confidence interval for all overlapping windows from one genome pair.** The general probabilistic Hoeffding theorem is cited background, not part of the Lean formalization.

## Verify and reproduce

```bash
python3 checks/verify.py
python3 checks/independent_literal.py
python3 lean/scripts/sync_challenge.py --check
python3 lean/scripts/static_audit.py
python3 checks/validate_metadata.py
python3 checks/package_submission.py
```

The independent checks cover short-word laws, direct enumeration of matches and perturbations of the background. The [paper map](docs/PAPER_MAP.md) records the finite statements and model assumptions.

## Lean and Palomar package

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`:

| Path | Contents |
|---|---|
| `docs/` | Self-contained paper/PDF, source audit and exact paper-to-Lean map. |
| `lean/HoldoutCalibration/` | Canonical definitions and finite proofs. |
| `lean/palomar/HoldoutCalibration/` | Independent Challenge, Solution, comparator and v0.4 metadata. |
| `checks/` | Actual sequence collector, estimator, exact independent checks and package scripts. |
| `submission/` | Deterministic submission archive, manifest, checksum and instructions. |

Run the pinned build and audit from `lean/`.

```bash
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/HoldoutCalibration/comparator.json
```

See the [local project paths](submission/README.md) and [archive](submission/submission.zip).

## Remaining question

The broader 2017 question remains open here: prove an efficient whole-genome sampling/selection scheme, control overlapping-candidate dependence, handle backgrounds beyond the common-marginal product class, treat heterogeneous rates, partial homology and indels, and test tree accuracy at high divergence. Original FSWM's greedy one-to-one assignment and its global reuse of sequence positions are not covered. The selected homology fraction is recovered; the preselection fraction is not identified without acceptance information.

## Credits and license

Apache-2.0; see [LICENSE](LICENSE).
