# Mismatch survival with heterogeneous local homology

**Status: Partial** for the original catalogue question. The exact calibration, mixture-identification and counting theorems are claimed; the full practical SlopeTree extension remains open.

**Question:** `bromberg2016.2` (SlopeTree with mismatches, 2016).

This package develops an exact conditional population-level extension.  Given the stated
fixed-start expected exit law, a normalized first difference of mismatch-survival counts
followed by a known-background filter produces power moments
of the homologous match probabilities.  The main result identifies any mixture
of at most `s` distinct probabilities from `2s` transformed moments.  A three-moment
dispersion certificate distinguishes a single rate from genuine heterogeneity.

The observable statistic uses one fixed set of candidate starts for all lengths, including
all pairs of starts with room for a chosen maximum window inside each input protein.
The sequence model has independent sites and uniform marginals.  Off-diagonal comparisons
are handled by a backwards finite-kernel argument, including overlapping windows.  The
collection may have arbitrary permutations, gains and losses of whole homologous blocks.
Within-block indels, nonuniform composition, SlopeTree's nit scores and its filtering pipeline
are outside this result.

**Status:** reviewed research draft; the original practical question remains partial.
Lean was reviewed as source, without compilation.  No kernel verification or Palomar
submission is claimed.  The negative-binomial law and finite moment inversion are classical;
the candidate contribution is their exact combination for mismatch-survival
counts with unknown background amplitude and heterogeneous local homology.

## Layout

[Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex) contain the manuscript;
`lean/MismatchSurvival/` contains the proof draft;
`lean/palomar/MismatchSurvival/` the independent challenge and solution; `checks/` the exact
arithmetic checks and prototype.  The layout follows
`fischer2025-perfect.3-fixing-taxon-extremum`.

## Results

For mismatch budget `r`, background match probability `q`, background amplitude `B`,
and homologous components `(p_j,H_j)`, let `S(k)` be the expected count of starts
surviving `k` comparisons with at most `r` mismatches.  Define

\[
U_n=\frac{S(n+r)-S(n+r+1)}{\binom{n+r}{r}},\qquad V_n=U_{n+1}-qU_n.
\]

Then

\[
V_n=\sum_j H_j(1-p_j)^{r+1}(p_j-q)p_j^n.
\]

- **Arbitrary finite mixtures:** `2s` transformed moments identify any mixture of at
  most `s` distinct probabilities in `q < p < 1`.  This uses `2s+2` consecutive
  expected survival counts; there is no fixed bound on `s` in the theorem.
- **An exact heterogeneity certificate:** `V_0 V_2 - V_1²` is nonnegative, and is zero
  exactly when the positive interior support has at most one element.
- **Endpoint recovery:** perfectly identical mass (`p=1`) is recovered using the total
  candidate count after the interior mixture is identified.  Homology with `p=q`
  remains indistinguishable from background.
- **Calibration:** one component has `p=V_1/V_0`; under heterogeneous nonnegative
  mixtures successive calibrated ratios are nondecreasing.  A deterministic error
  bound quantifies the one-component ratio's sensitivity.

The new `Assembly.lean` derives the exit law directly from the original independent
site-pair probabilities. It proves the full mismatch-set distribution, identifies
the mismatch set with ordinary raw-string offset coordinates, evaluates prefix and
full survival on the same sampled string, averages over arbitrary later suffixes,
and groups finite candidate expectations into moments. The offset bound prevents
default-value lookups. The final `actual_candidates_transform` needs no assumed
survival-exit identities.

The exact probabilistic scope is a finite family of candidate marginals with uniform
site marginals. Candidates may overlap and need not be independent. Their consistency
with a common input-block experiment is a model assumption; the Lean source does not
construct a whole genomic collection or prove that collection's marginalization.

## Reproduce

From this directory:

```bash
python checks/verify.py
python checks/check_assembly.py
python checks/check_counting.py
python lean/scripts/sync_challenge.py
python lean/scripts/static_audit.py
```

The counter and transform use Python's standard library.  Exact rational Prony checks
also require SymPy.  A reference command on two FASTA collections is:

```bash
python checks/count_survival.py left.fasta right.fasta --maximum 12 --budget 2 --alphabet-size 4 --engine sort
```

The CLI reports empirical counts and candidate ratios.  It does not label an empirical
zero determinant a proof of homogeneity or report confidence intervals.  The new exact masked-word engine sorts and aggregates projected prefixes. For fixed
maximum window length and mismatch budget it is near linear in input size, without
enumerating candidate pairs. An optional `--engine hash` uses expected-time dictionaries.
Keys and counts are exact integers; cost grows with their bit widths and combinatorially
with the mismatch budget. The original quadratic counter remains an independent reference.

This counting strategy and triangular recurrence are established work by
[Kuksa–Huang–Pavlovic (2008)](https://proceedings.neurips.cc/paper/2008/hash/ffd52f3c7e12435a724a8f30fddadd9c-Abstract.html)
and [GaKCo (2017)](https://arxiv.org/abs/1704.07468). Their integration preserves the same
maximum-window candidate starts at every shorter length. `Counting.lean` proves the
mask identity, inversion, frequency-table equality, literal-coordinate bridge, and equality
of the computed expectation transform.

Verification passed with exact arithmetic: 6,648 counter comparisons, 381 complete
sequence assignments checking 158 pattern probabilities, 12 directly enumerated
survival-expectation bins, 200 terminating-prefix identities, 360 finite-mixture cases,
30 rational Prony recoveries, and 216 error-bound cases.  The static audit checks all
60 independent challenge signatures, copied definitions, and admission-free library
and solution sources.  The new counting engines also pass 23,064 exhaustive binary comparisons and 324
collection/Unicode/large-word comparisons against independent enumeration. See
`checks/counting-verification.json`; its timing illustration is not a phylogenetic benchmark.
Logs are in `checks/verification.json` and
`checks/static-audit.json`.
The direct assembly also passes 34,100 complete raw-assignment checks across 125
suffix-conditioned models, including 1,550 mismatch-pattern probabilities and 375
same-world survival exits. See `checks/assembly-verification.json` and the
[verification checkpoint](docs/VERIFICATION.md) for the scope and source-review record.

## Formalization and submission status

The Lean and Mathlib versions are pinned to `v4.37.0-rc1`.  `Challenge.lean` copies the
definitions and contains the 60 intentional theorem placeholders; it imports neither
the proof library nor the solution.  `Solution.lean` supplies the corresponding library
proofs.  The v0.4 `formalization.yaml` passes the official schema, and `comparator.json`
lists all targets.  `lean/scripts/Audit.lean` is supplied for a later kernel axiom audit.

The [prepared Palomar archive](submission/palomar-submission.tar.gz) contains the
complete source project and paper. Rebuild it with
`python3 checks/package_submission.py`; its checksum is in `submission/SHA256SUMS`.
After extraction the project path is `bromberg2016.2-mismatch-survival/lean`.

The later mechanical verification commands are:

```bash
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/MismatchSurvival/comparator.json
```

**Lean compilation, kernel auditing, Comparator and NanoDa were not run.**  The files
are source-reviewed proof drafts, and elaboration errors may remain.  No submission or
acceptance is claimed. The paper's numbered finite-program, raw-candidate, and algebraic
results are mapped to Lean declarations. Whole-genome joint-model construction, Python
implementation refinement, and empirical statistical accuracy are outside the formal
claims.

## What remains open

The finite population result does not prove consistency from one growing dependent
sequence, nor does it implement SlopeTree's nit scores or filtering.  Extending to
nonuniform composition, within-block indels, arbitrary site-rate variation, integration with SlopeTree filtering, and demonstrating better phylogenetic accuracy remain open.
The exact finite-mixture inversion can also be poorly conditioned when components
are close or near the excluded endpoints.  No broad novelty certification is claimed.

## Sources

- Bromberg, Grishin and Otwinowski (2016),
  [doi:10.1371/journal.pcbi.1004985](https://doi.org/10.1371/journal.pcbi.1004985).
- Morgenstern, Schöbel and Leimeister (2017),
  [doi:10.1186/s13015-017-0118-8](https://doi.org/10.1186/s13015-017-0118-8).
- Röhling and colleagues (2020),
  [doi:10.1371/journal.pone.0228070](https://doi.org/10.1371/journal.pone.0228070).

The 2017 work already gives a negative-binomial description and a mode-based estimate.
The 2020 work already gives Slope-SpaM and its single-rate slope correction.  Neither is
claimed here as new.

## Credits and license

The-Anh Vu-Le directed the work.  OpenAI ChatGPT agents developed the proof, code and
manuscript and performed mathematical and source review.  No human line-by-line review
is claimed.  The repository's Apache-2.0 license applies.
