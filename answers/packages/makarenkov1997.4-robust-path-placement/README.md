# Robust path placement in circular-order tree fitting

**Claimed** for weighted absolute deviations and maximum absolute error. **Literature** for weighted least squares, the example in the original question. For a fixed Yushmanov order each insertion optimizes the chosen loss over the current allowable path, preserving the previous tree distances. With fixed anchors the entire fit takes $O(n^2\log^2(n+1))$ arithmetic operations for weighted absolute deviations, and $O(n^2)$ for squared or maximum loss. [Paper](docs/paper.pdf) · [TeX](docs/paper.tex)

The weighted stepwise construction of Makarenkov and Leclerc and the weighted least-squares placement algorithm APPLES are prior work. Our sweep also fits weighted absolute residuals by dynamic weighted medians, or maximum error by maintaining extrema. For minimax fitting with both endpoints observed, bounded distance noise $\eta$ implies combined location and pendant-length error at most $2\eta$ on a fixed old path. An example attains this bound. [Original question, §5](https://doi.org/10.1090/dimacs/037/11) · [Weighted construction](https://doi.org/10.1007/s003579900040) · [APPLES](https://doi.org/10.1093/sysbio/syz063)

## Run

The standard-library Python program computes the original order from the dissimilarities and the two anchors, fits each insertion, and reports edges and incremental scores as exact rational numbers.

~~~sh
python3 checks/placement.py checks/example.json --loss absolute
python3 checks/placement.py checks/example.json --loss square
python3 checks/placement.py checks/example.json --loss max
python3 checks/verify.py
~~~

Use a complete symmetric guide distance matrix. A symmetric weight matrix is optional. Zero weights omit observations from the fit. In maximum-error mode, positive weights select the observations included in the maximum. Anchor indices default to the first and last matrix indices. The example reconstructs the exact four-leaf input distances with zero insertion error. The independent oracle checks 420 optimizations on rational path data, including zero weights and zero-length edges, and 63 end-to-end reconstructions of exact tree metrics.

## Lean and Palomar

The full pinned build and all ten original targets pass NanoDa and Lean. The enforcing whole-project audit checks 51 declarations with only the standard three axioms. All 19 original library statements and every original Lean file/configuration are unchanged. Shared definitions and official v0.4 metadata are checked. [Submission files](lean/palomar/RobustPlacement)

| Paper | Lean coverage |
| --- | --- |
| Theorems 1–2 | Path residual splitting, separable unconstrained fitting, convexity, the three-face principle and constrained scalar fits. |
| Theorem 3 | Weighted median, mean and midrange minimization. The data structures, algorithm and arithmetic analysis appear in the paper and implementation. |
| Theorem 4 | The two-anchor error bound and the unavoidable minimax loss in the sharpness example. The explicit tree realization is given in the paper. |

[Implementation](checks/placement.py) · [Credits](docs/CREDITS.md)

[Source review and exact scope](docs/VERIFICATION.md) · [Review packet](SUBMISSION.md) · [Checked standalone archive](submission.zip).
