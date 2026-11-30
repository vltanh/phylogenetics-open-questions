# Exact reversible-model reconstruction of population size and speciation times

**Question:** [`peng2022.1`](https://doi.org/10.1093/bioinformatics/btac679), extending MAPCL beyond JC69. **Status:** substantive partial result; exact identification and reconstruction in the stationary homogeneous reversible, common-population, molecular-clock model. A complete general-GTR MAPCL optimizer remains open.

## Results

For stationary frequencies `π`, normalized generator `Q`, `S = diag(sqrt(π)) Q diag(1/sqrt(π))`, and population parameter `θ > 0`, the exact whitened pair distribution at MRCA age `t` is

\[
A_t=e^{2tS}(I-\theta S)^{-1}.
\]

This formula is obtained by integrating actual two-tip pruning over the exponential coalescent delay; the pair spectral representation itself is credited background.

| Regime | Reconstruction or exact obstruction |
|---|---|
| Known Q, two distinct positive decay rates `a < b` | A strictly increasing scalar log contrast identifies `θ`; each age then follows from a logarithm. |
| Unknown normalized Q, two unequal pair ages | `H = log(A_s) − log(A_t)` gives `S = H / (−Σ π_i H_ii)`. This is basis independent and permits repeated eigenspaces. |
| One positive decay rate | The generator is F81. Pair distributions identify exactly `t + log(1 + θλ)/(2λ)` and have a common-age-shift fibre. |
| F81 with a third contrast | For normalized pair moments `x,y` and triple moment `m`, `R = xy²/m²` gives `θλ = 2(R − 1 + sqrt(R(R − 1)))`. This includes zero internal length. |
| At least three positive stationary states | A centered nucleotide indicator with nonzero third moment always exists. Asymmetric binary F81 also works; binary symmetric contrasts have zero third moment. |

The unknown-generator result requires unequal pair ages, supplied by a resolved three-tip clock tree with a positive internal branch. General unknown-GTR star trees are outside that result. The F81 inverse works at the star boundary. Rate normalization fixes mutation-time units; it does not provide a calendar calibration.

## Files and reproduction

- `docs/paper.tex`, `docs/paper.pdf`: full draft with proofs and explicit prior-art boundary.
- `checks/reconstruct.py`: usable unknown-Q and F81 reconstruction functions. Inputs are exact population probabilities; unsuitable empirical matrices are rejected, without regularization.
- `checks/verify.py`: independent symbolic identities and direct finite-state pruning/coalescent integration.
- `lean/ReversibleTimes/`: seven source modules, with 73 complete theorem drafts.
- `lean/palomar/ReversibleTimes/`: independent Mathlib-only Challenge and Solution, Comparator configuration, official metadata and schema.
- `SUBMISSION.md`: exact verification handoff and remaining gates.
- `submission.zip`, `SHA256SUMS`: reproducible source bundle and integrity manifest.

From this directory:

```sh
python3 checks/reconstruct.py
python3 checks/verify.py
python3 lean/scripts/sync_submission.py --check
python3 checks/check_metadata.py
python3 checks/package.py
```

Numerical dependencies are NumPy, SciPy, and SymPy; the recorded versions are in `checks/verification.json`. The canonical run passed seven exact symbolic identities, 20 general-GTR direct-pruning cases, one repeated-spectrum K80 case, six full F81 site-pattern tensors, and five diagnostic rejection cases. Maximum observed errors were `2.75e-14` in Q, `2.72e-13` in θ, and `1.08e-13` in ages. Twelve further independent coordinating-agent cases are recorded in `checks/independent_review.json`.

## Formal correspondence and verification status

| Paper component | Main source |
|---|---|
| Pair waiting-time integration | `Histories.lean` |
| Scalar contrast, derivative, inverse, bracket, fibre | `Modes.lean` |
| Matrix logarithms and unknown-generator injectivity | `Matrices.lean` |
| Actual pruning, finite spectral integration, observable marginals, whitening | `Model.lean` |
| Actual F81 transition/pruning and nested early/late histories | `Moments.lean` |
| Closed F81 inverse, data-level injectivity, one-rate classification | `F81.lean` |

The formal model declares the standard stationary reversible CTMC semigroup/spectral identities and Kingman history densities. It proves their integration and every new inverse identity; it does not assume the desired integrated pair law, triple moment, or recovery theorem. Standard tree-to-pair sampling consistency and ultrametric graph reconstruction are cited mathematical background rather than a separate formalized tree library.

**Lean has not been compiled**, as requested. The proof scripts have no solution admissions or new axioms and are checked by literal source synchronization and source review. The Challenge's intentional targets are the only `sorry` placeholders. The executable audit is written to reject dependencies outside `propext`, `Classical.choice`, and `Quot.sound`; its runtime execution, kernel replay, Comparator, NanoDa, and Palomar submission remain pending. See `docs/REVIEW.md`.

## Remaining work

The original quartet posterior optimizer, finite-sample stabilization and statistical efficiency, gamma/invariant-site mixtures, varying population sizes, nonclock trees, and general unknown-GTR star-tree identification remain open here. `docs/SOURCES.md` records the screen against previous repository work and the 2024 JC69 follow-up; that existing result is not claimed as new.
