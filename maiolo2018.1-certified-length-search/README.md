# Certified length search for Poisson-indel alignment

**Question:** [`maiolo2018.1`](https://doi.org/10.1186/s12859-018-2357-1), the proposed early termination of the PIP length-layer dynamic program.

**Result:** the best completed-alignment likelihood need not be unimodal in alignment length. Stopping after the first decrease can lose an arbitrarily large factor, and waiting for any fixed number of consecutive decreases is also unsafe. A separate suffix certificate permits exact stopping without that assumption.

This is a new research draft following `fischer2025-perfect.3-fixing-taxon-extremum`. The [paper](docs/paper.pdf), [LaTeX source](docs/paper.tex), and [Lean project](lean/) give the same finite mathematical statements and arguments. The Lean proofs are **source-reviewed and uncompiled**, as requested. No kernel verification or external submission is claimed.

## Small concrete example

Align `CAA` and `TTC` on a positive-branch two-tip JC-PIP tree. Set the insertion/deletion ratio to `8/43`, total-path deletion survival to `1/2`, and total-path JC attenuation to `39/43`. The observable-column intensities are

- equal letters: `40/43²`;
- unequal letters: `1/43²`;
- each singleton: `1/43`.

The best likelihoods at lengths 3, 4, 5, and 6, divided by their common positive factor, are:

| Alignment length | 3 | 4 | 5 | 6 |
|---:|---:|---:|---:|---:|
| Scaled best score | `1/6` | `1/24` | `1/3` | `1/720` |

The first decrease occurs at length 4, but length 5 has twice the score of length 3. Its optimal path is `YYMXX`, aligning `--CAA` with `TTC--`.

The example still has a **unique global maximizing length**. The result concerns unimodality and decline-based stopping, not failure of global uniqueness.

## Uniform strengthening

For all `n ≥ 2`, take `C A^(n−1)` and `T^(n−1) C`. With mismatch intensity `g²`, identity intensity `R g²`, and singleton intensity `g`, the exact normalized optimum at length `k` is

`F(k) = R/k!` when `k = 2n−1`, and `F(k) = 1/k!` otherwise.

The proof uses literal three-move alignment paths. Their paired positions form an ordered matching. The sole possible letter identity pairs the first position of the first word with the last position of the second; selecting it excludes every other pair. Explicit paths attain every stated optimum.

For `n = 3`, the optimal/first-decrease score ratio is `R/20`, unbounded as `R` grows. For patience `h ≥ 1`, choose `n = h+2` and `R = 2(2n−1)!/n!`: the first `h` transitions strictly decrease, then the score doubles its initial value.

All weights arise from actual JC-PIP parameters with strictly positive finite branches and rates. The insertion/deletion ratio can be fixed in advance at any positive value, including the observed sequence length. The source includes the finite JC hidden-state sum and the positive logarithmic rate realization.

## Certified replacement

For arbitrary nonnegative column intensities, compute the ordinary suffix maximum-product table `D[i,j]`. A suffix appended after `k` columns consumes at least

`r = max(m−i, n−j)`

more columns. Its remaining normalized score is at most

`D[i,j] * k!/(k+r)!`.

Multiply this by the best prefix score at each reachable state of the current layer, and take the maximum over incomplete states. Stop once this bound is at most the best complete score already found. Use a strict comparison to exclude omitted ties as well.

The proof includes a concrete frontier recursion and covers **every longer completed alignment**, not merely one favored path. Preprocessing and additional storage are `O((m+1)(n+1))`; each processed layer needs one scan of that size. Worst-case time and the baseline traceback storage remain unchanged.

Run the exact-rational reference implementation:

```sh
python3 checks/certified_align.py CAA TTC
python3 checks/certified_align.py CAA TTC --full
python3 checks/certified_align.py CAA TTC --preserve-all
```

The default parameters are the three-letter witness. Scores omit the common PIP exponential factor, which does not affect optimization or the certificate. `--preserve-all` uses strict pruning; the program still returns one maximizing alignment.

## Verification

```sh
python3 checks/verify.py
python3 checks/independent_pruning.py  # also requires mpmath
python3 lean/scripts/sync_package.py --check
python3 lean/scripts/check_sources.py # requires PyYAML and jsonschema
```

The exact checker passed 18,049 literal complete paths, 24 contrast-family instances, 12 fixed-ratio instances, 200 general nonnegative weight matrices, 1,000 frontier identities, and 53,496 exact suffix inequalities. Separate coordinating-agent checks independently enumerated the small families and evaluated 24 raw continuous-time PIP column intensities at 80-digit precision. These checks support, but do not replace, the proofs.

The paper has been rendered and visually reviewed. The [review record](REVIEW.md) distinguishes mathematical/source review from checks that have not been executed.

## Package

- `docs/`: manuscript source/PDF, selection record, and checkpoints for older tracks.
- `lean/PIPLength/`: concrete definitions and complete proof-term drafts.
- `lean/palomar/PIPLength/`: independent Challenge, importing Solution, Comparator configuration, and formalization metadata.
- `lean/scripts/`: definition/signature synchronization, source guards, prepared axiom audit, official v0.4 schema, and target list.
- `checks/`: exact solver, independent enumeration and pruning checks.
- `SUBMISSION.md`: reproducible package and Palomar validation handoff.
- `SOURCES.md`: primary-source fidelity, novelty-search boundary, and current-code scope.
- `submission.zip`: deterministic source archive with payload and archive hashes.

See [SUBMISSION.md](SUBMISSION.md) for the exact project/configuration paths. No Palomar submission, acceptance, human peer review, or exhaustive priority assessment has occurred.

## Limits and attribution

The original PIP thinning likelihood, JC transition formula, ordinary dynamic programming, and general branch-and-bound idea are established background. The proposed contribution is the exact PIP-realizable obstruction, its uniform strengthening, and the specific factorial-aware certificate.

This concerns a fixed progressive merge. It does not optimize over all possible MSAs and guide trees, certify truncated posterior sums, or prove a universal quadratic-time algorithm. The inspected ProPIP source does not actively execute the declining-endpoint rule; this package makes no claim that a current binary returns the erroneous alignment.

The-Anh Vu-Le directed the question selection and requested the package. OpenAI ChatGPT agents developed the mathematics, implementation, manuscript, and Lean drafts, with separate agent review. No person has reviewed the proofs line by line. License: Apache-2.0, following the repository.
