# Testing for hybridization in binary quartets

Independent binary characters on a common quartet tree obey a testable fourth-moment bound even with asymmetric, character-specific equilibrium frequencies and branch lengths. The test detects some positive four-cycles. Others agree exactly with positive mixtures on a resolved tree. Without a root equilibrium restriction, even one fixed nonhybrid topology makes every level-alpha test reject with probability at most alpha on every alignment. This precludes model-free inference of hybridization.

[Question](../../../questions/cavender1981.1.json) · [Cavender](https://doi.org/10.1016/0025-5564(81)90087-0) · [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex)

## What rejection means

For each candidate split, compare the fourth sign moment with both pair moments on its sides. A test of the equilibrium model rejects when every split violates a bound beyond the sampling tolerance. A constant column contributes zero to each difference. Section 2 gives the calibration when only variable sites are retained. The test requires independent sites and a common split. Rejection supports a hybrid history when the equilibrium tree and the specified cycles exhaust the alternatives.

In Section 4, `family true` uses an out-of-equilibrium root and a shared redraw distribution. In `family false` the root is uniform and the redraw means of the leaves can vary. Both prevent informative tests that must control false positives throughout the corresponding tree family.

## Reproduction

Run `python3 checks/verify.py` and compare its output to [the rational data](checks/results.json). The program computes the displayed-tree laws from hidden signs, checks the moment bounds at biased and boundary parameters, tests the open overlap witness, and solves for positive mixing weights reproducing the detectable example in each nonstationary family.

From `lean/` run `lake build` followed by `lake env lean scripts/Audit.lean`. The audit checks the solution separately from the statement templates. The [comparator](lean/palomar/CavenderQuartet/comparator.json) lists the public theorems. The [standalone archive](palomar-source.zip) includes these sources, the manuscript and the independent checks. Run `python3 checks/package.py --check` from the package root to check the archive and its [checksum](palomar-source.sha256).

## Proof map

Lean proves the tree and cycle bounds from the kernels, variable-site conditioning, the product-law risk bound, open detection and overlap, and the pointwise limit and exact mixtures for the nonstationary families. The manuscript explains root placement, continuous time, conditioning on a set of retained indices, averaging over general regimes and the power limit. The finite examples use separate rational calculations.

The [definitions](lean/CavenderQuartet/Defs.lean) specify the transition kernels, sign products, scores and risk. [Sign](lean/CavenderQuartet/Sign.lean) factors the conditional moments. [Concentration](lean/CavenderQuartet/Concentration.lean) proves the exponential bounds by the finite product formula, using the same moment-generating-function method as [the short-locus analysis](../chou2015.4-outgroup-short-loci/lean/ShortLocusSummary/Concentration.lean). The public names below belong to `CavenderQuartetChallenge`.

| Theorem | Implementation | Manuscript |
| :--- | :--- | :--- |
| `tree_cherry_bounds` | [Stationary](lean/CavenderQuartet/Stationary.lean) | Lemma 1, equilibrium trees |
| `stationary_bounds` | [Stationary](lean/CavenderQuartet/Stationary.lean) | Lemma 1, equilibrium trees |
| `stationary_law` | [Main](lean/CavenderQuartet/Main.lean) | Section 1, stationarity |
| `variable_null` | [Main](lean/CavenderQuartet/Main.lean) | Section 2, conditional null |
| `power_bound` | [Main](lean/CavenderQuartet/Main.lean) | Theorem 5, arbitrary alternative laws |
| `cycle_moments` | [Moments](lean/CavenderQuartet/Moments.lean) | Lemma 1, displayed trees |
| `cycle_law` | [Laws](lean/CavenderQuartet/Laws.lean) | Section 1, positivity and normalization |
| `mixture_null` | [Score](lean/CavenderQuartet/Score.lean) | Theorem 2, stability under averaging and sampling |
| `average_null` | [Score](lean/CavenderQuartet/Score.lean) | Theorem 2, stability under averaging and sampling |
| `score_error` | [Score](lean/CavenderQuartet/Score.lean) | Theorem 2, stability under averaging and sampling |
| `finite_test` | [Test](lean/CavenderQuartet/Test.lean) | Theorem 2, type I and II errors |
| `detectable_witness` | [Detection](lean/CavenderQuartet/Detection.lean) | Theorem 3, positive margin |
| `detectable_neighborhood` | [Detection](lean/CavenderQuartet/Detection.lean) | Theorem 3, positive margin |
| `law_eq_of_moments_eq` | [Walsh](lean/CavenderQuartet/Walsh.lean) | Section 3, Fourier inversion |
| `matrix_determinant` | [Determinant](lean/CavenderQuartet/Determinant.lean) | Theorem 4, triangular factorization |
| `overlap_witness` | [Overlap](lean/CavenderQuartet/Overlap.lean) | Theorem 4, exact equality and open region |
| `overlap_neighborhood` | [Overlap](lean/CavenderQuartet/Overlap.lean) | Theorem 4, exact equality and open region |
| `no_power_on_overlap` | [Overlap](lean/CavenderQuartet/Overlap.lean) | Theorem 4, exact equality and open region |
| `drift_law` | [Drift](lean/CavenderQuartet/Drift.lean) | Section 4, pendant bias |
| `displaced_law` | [Drift](lean/CavenderQuartet/Drift.lean) | Section 4, root disequilibrium |
| `pointwise_limit` | [Drift](lean/CavenderQuartet/Drift.lean) | Theorem 5, pointwise size bound |
| `saturated` | [Saturation](lean/CavenderQuartet/Saturation.lean) | Theorem 6, exact mixtures |
