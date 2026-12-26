# Evolutionary distance from mismatch profiles of one DNA sequence pair

Partial result for [chan2014.3](../../../questions/chan2014.3.json).

For uniform independent DNA sites under equal-input substitution with correlation rho, projecting global mismatch profiles onto distinct characters at varying separations gives a score with mean rho squared and mean squared error at most 2/(k-1) + 4/(L-k+1). Its clipped square root consistently estimates rho as both word length and window count grow, provided the degree-two eigenvalue is nonzero. Radius one qualifies. The ordinary squared profile distance has an invertible population mean for every radius below k.

The projected score requires the profiles or the sequences. The result leaves the expectation of the original nonlinear normalized score, indels, unknown composition and dependence across ancestral sites open.

## Projected score

For each lag from 1 through `k-1` take the signed product of the purine contrast at the window start and the A/C versus G/T contrast at that lag. Sum these products over all overlapping windows within each sequence. The dot product of the resulting vectors divided by `(k-1)(L-k+1)` is the projected score. Each vector can be recovered from the global mismatch counts whenever the degree-two eigenvalue is nonzero. For `0 <= r <= k` the projection loses its signal exactly when `r = k` or `4r = 3(k-1)`.

The `--lag-score` option computes these vectors from DNA sequences by exact integer convolution. The squared correlation interval has failure probability at most `--alpha` under the model. The example below gives a score of `1/3` and the whole interval `[0,1]`. Clipping and taking a square root estimates correlation. For positive correlation the distance in substitutions per site is `-3/4 log(rho)`.

## Population calibration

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

The calibration is strictly decreasing for **every `r < k`**. At `r = k`, all features are constant and the signal vanishes. For `r < k` the degree-one weight is

\[
A_1=\frac{3Nk}{4^k}\left(3^r\binom{k-1}{r}\right)^2>0.
\]

This gives a unique population inverse, rational bisection brackets, and the deterministic error bound

\[
|\rho-\sigma|\le\frac{|\mathcal D(\rho)-\mathcal D(\sigma)|}{2A_1}.
\]

The observed squared distance is `Sxx + Syy - 2 Sxy`. The inverse targets its expectation. Use `--moment` for an externally estimated mean. The program reports values outside the model range and flags the full-radius feature as constant.

## Reproduction

See the [paper](docs/paper.pdf), [literature](docs/SOURCES.md), [Lean map](docs/FORMALIZATION.md) and [check results](docs/verification.json). The calibration program uses the Python standard library. Independent enumeration uses NumPy. Metadata validation uses PyYAML and jsonschema.

```sh
python3 software/calibrate.py --lag-score --k 3 --radius 1 --x ACGTACGT --y ACGTTCGA
python3 software/calibrate.py --k 3 --radius 1 --length 100 --moment 33075/32 --iterations 20
python3 checks/verify.py
python3 checks/independent_literal.py
python3 lean/scripts/sync_challenge_defs.py
python3 checks/validate_metadata.py
python3 checks/build_submission.py --check
```

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.
