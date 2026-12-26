# Furnas ranks under Yule and uniform sampling

This draft answers question `fischer2023-balance.42` with exact means and variances under Yule and uniform labelled-tree sampling. The algorithm needs complete rank distributions only through half the largest leaf count. The manuscript also gives the scaled Yule deficit law and the singular continuous PDA limit.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone archive](submission.zip) · [Archive checksum](submission.sha256)

With `algorithm/` on the Python import path, call `moments.moments(N, model)` to obtain a mapping from leaf count to the exact mean and variance. Use `"Yule"` for the Yule model and `"PDA"` for the uniform labelled-tree model. The implementation uses the Python standard library.

Run `lake build` from `lean/` with the pinned toolchain and Mathlib revision. Lean verifies the ordered and folded split laws, both rank-block formulas, the finite moment recurrence using the published one-based rank bound for equal-size daughters, and two algebraic steps in the limiting laws. The manuscript proves convergence, the asymptotic moment constants and singularity of the PDA limit.

Check the bundle with `sha256sum -c submission.sha256`. After extraction, run `sha256sum -c MANIFEST.sha256` from the package directory. Rebuild the archive with `python3 checks/package.py`.
