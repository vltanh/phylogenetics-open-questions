# Adjacent swaps and the variance of a longest common subsequence

For two independent uniform binary words of length $n\ge2$, the length $L_n$ of a longest common subsequence satisfies $\operatorname{Var}(L_n)\le37n/160$. The variance equals $1/4$ at length one and $23/64$ at length two.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](../../../questions/chvatal1975.2.json) · [Published bound](../chvatal1975.2-binary-lcs-variance/README.md)

## Why swaps help

Complement symmetry eliminates all odd Fourier coefficients. The published $n/4$ bound can be approached only if almost every bit flip changes the score and almost all the flip energy comes from degree two. Swapping adjacent letters costs at most one match. When few flips leave the score unchanged, the derivatives at neighboring positions therefore agree on most inputs with equal letters at those positions. Symmetry of the quadratic coefficients then limits the size of each coefficient. A moment estimate quantifies the resulting loss of energy at degree two.

The saving is linear. Chvátal and Sankoff asked whether the variance is $o(n^{2/3})$.

## Verification

[Definitions](lean/FairLCS/Defs.lean) index the input by a word selector and a position in `Fin n`. The score uses the maximum cardinality of a set of pairs with equal letters and strict order in both coordinates. Uniform averaging over this cube gives each ordered word pair the same mass.

From `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The audit covers the library and [Solution](lean/palomar/FairLCS/Solution.lean). The independent [Challenge](lean/palomar/FairLCS/Challenge.lean) imports the definitions and contains statement placeholders.

Run `python3 -B check.py` with Python 3.10 or later for independent checks. The [script](check.py) computes the scores by prefix dynamic programming, applies a Walsh transform and checks the estimates on short words in exact arithmetic.

## Proof map

| Declaration in `FairLCSChallenge` | Manuscript or source |
|---|---|
| `parseval` | Section 2, Fourier analysis of flips |
| `flip_energy` | Section 2, Fourier analysis of flips |
| `noOdd` | Section 2, Fourier analysis of flips |
| `pairCoef` | Section 2, quadratic level and variance |
| `levelTwo` | Section 2, quadratic level and variance |
| `spectral` | Section 2, quadratic level and variance |
| `second` | Section 4, moments of a linear form |
| `fourth` | Section 4, moments of a linear form |
| `sixth` | Section 4, moments of a linear form |
| `correlation` | Section 4, moments of a linear form |
| `gap_pos` | Section 2, projection energy |
| `polynomial` | Section 4, polynomial majorant and local cost |
| `momentBound` | Section 4, polynomial majorant and local cost |
| `numeric` | Section 4, polynomial majorant and local cost |
| `localCost` | Section 4, polynomial majorant and local cost |
| `close` | Section 3, coefficient bounds from ties |
| `opposite` | Section 3, coefficient bounds from ties |
| `neighbor` | Section 3, coefficient bounds from ties |
| `attain` | Section 1, ordered matchings and edits |
| `negative` | Section 1, ordered matchings and edits |
| `single` | Section 1, ordered matchings and edits |
| `swapCost` | Section 1, ordered matchings and edits |
| `lipschitz` | Section 1, local derivative inequality |
| `adjacent` | Section 1, local derivative inequality |
| `published` | Section 2, complement symmetry bound |
| `improved` | Section 4, variance bound for length at least three |
| `lengthTwo` | Section 5, exact short cases |
| `lengthOne` | Section 5, exact short cases |
| `bound` | Theorem 1, all lengths at least two |
