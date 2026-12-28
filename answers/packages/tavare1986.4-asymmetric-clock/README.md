# Calibrated dates under third-position asymmetry in albumin and alpha-fetoprotein

With a root age of 80 million years, the draft fits terminal base compositions at a shared reset rate to third positions of human, rat and mouse reference transcripts. For the primary albumin alignment the mouse and rat date ranges from 32.06 to 32.87 million years against a stationary estimate of 31.84. For alpha-fetoprotein the range is 35.35 to 35.81 against 34.62. The choice of outgroup comparison shifts dates more than the composition effect.

[Question](../../../questions/tavare1986.4.json) · [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source](https://www.columbia.edu/cu/simontavare/STpapers-pdf/T86.pdf#page=15)

The aligned third positions come from the versioned RefSeq records below. The historical alignments have different lengths. Each comparison uses the same columns for the pooled stationary and asymmetric fits. The ranges are the limits of exact fits to selected moments. They have no confidence level. The internal branch preserves the unknown root composition, and the terminal reset distributions are free. Under fully independent rates, changing any positive branch duration and inversely scaling its generator preserves the data law.

## Reproduction

Run `python3 -B dates.py` and `python3 -B check.py` in this directory using the standard library with assertions enabled. The [manifest and counts](counts.json) contain the version, inclusive coding coordinates, SHA-256 of the uppercase coding sequence including the stop, and third-position histograms. The order is lexicographic over A,C,G,T in human, rat, mouse order. Labels H, R and M indicate the alignment anchor and the number is the gap opening cost. H8 is primary.

[Interval calculations](dates.py) report the stationary date, the lower and upper endpoints, and paired shifts. The jackknife row uses that same order. HM and HR recompute the fits using only the indicated outgroup comparison. [Direct verification](check.py) prints endpoint reset vectors in A,C,G,T order and checks the full joint law by summing over the ancestral letters. The solver permits boundary reset distributions.

For the optional [alignment reconstruction](prepare.py), save the GenBank text for each RefSeq accession under `records/` using the accession and version as the filename with suffix `.txt`. Run `python3 -B prepare.py records` and compare its JSON output with `counts.json`.

[NM_000477.7](https://www.ncbi.nlm.nih.gov/nuccore/NM_000477.7) · [NM_134326.2](https://www.ncbi.nlm.nih.gov/nuccore/NM_134326.2) · [NM_009654.4](https://www.ncbi.nlm.nih.gov/nuccore/NM_009654.4) · [NM_001134.3](https://www.ncbi.nlm.nih.gov/nuccore/NM_001134.3) · [NM_012493.2](https://www.ncbi.nlm.nih.gov/nuccore/NM_012493.2) · [NM_007423.4](https://www.ncbi.nlm.nih.gov/nuccore/NM_007423.4)

## Proof map

Lean proves kernel and centered-pair identities, the calibrated log ratio, elimination of terminal distributions, sharp feasibility and the interval of dates. It verifies rational bounds from the primary margins and agreement counts. The paper interprets the reset process. Alignment, data provenance, interval evaluation of logarithms and jackknife calculations use separate executable checks.

From `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The audit covers the library and [Solution](lean/palomar/ResetClock/Solution.lean). The [Challenge](lean/palomar/ResetClock/Challenge.lean) imports definitions and uses statement placeholders for the independent comparison.

| Declaration in `ResetClockChallenge` | Manuscript or source |
|---|---|
| `kernel` | Section 2, kernel and centered joint table |
| `propagate` | Section 2, kernel and centered joint table |
| `along` | Section 2, kernel and centered joint table |
| `centered` | Section 2, kernel and centered joint table |
| `trace` | Section 2, kernel and centered joint table |
| `clock` | Section 2, calibrated log ratio |
| `rescale` | Section 2, duration and rate rescaling |
| `inverse` | Section 3, Lemma 1 |
| `feasible` | Section 3, Lemma 1 |
| `scaled` | Section 3, Lemma 1 |
| `eliminate` | Section 3, Lemma 1 |
| `time_order` | Section 2, monotonicity of age |
| `smallest` | Section 3, Theorem 2, extrema |
| `loss` | Section 3, Theorem 2, extrema |
| `largest` | Section 3, Theorem 2, extrema |
| `interpolate` | Section 3, Theorem 2, interpolation |
| `between` | Section 3, Theorem 2, interpolation |
| `sharp` | Section 3, Theorem 2 |
| `endpoints` | Section 3, Theorem 2 |
| `dates` | Section 3, Theorem 2 |
| `certify` | Section 3, inner and outer certificates |
| `albInputs` | Section 4, primary moments and rational bounds |
| `albBounds` | Section 4, primary moments and rational bounds |
| `afpInputs` | Section 4, primary moments and rational bounds |
| `afpBounds` | Section 4, primary moments and rational bounds |
| `human_pair` | Section 2, path slopes and asymmetry |
| `ratio` | Section 2, path slopes and asymmetry |
| `stationarity` | Section 2, path slopes and asymmetry |
| `asymmetry` | Section 2, path slopes and asymmetry |
| `badPool` | Section 4, pooled ancestral composition |
| `bovineTable` | Section 1, arithmetic on reported evidence |
| `humanTable` | Section 1, arithmetic on reported evidence |
| `calibrationChange` | Section 1, arithmetic on reported evidence |
