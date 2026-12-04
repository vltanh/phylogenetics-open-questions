# A binomial expansion for the mean circular reversal distance

This package advances [wang2006-distance.6](../../../questions/wang2006-distance.6.json). For the circular signed model, an \(n\)-gene history can be contracted at every original adjacency it never cuts. The exact mean deficit \(k-\mathbb E D_{n,k}\), multiplied by the number of \(k\)-step histories, is a polynomial in \(n\) with nonnegative integer coefficients in the binomial basis and degree \(2k-2\) for \(k\ge2\). The coefficient algorithm also computes the full distance law. The first four step counts and the small-deficit bound below the critical scale give explicit alternatives to EDE in those regimes.

- [TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Source audit](checks/source-audit.md) and [exact checker](checks/verify.py)
- [Lean draft](lean/CircularReversalMean/Main.lean) and [proof inventory](LEAN.md)
- [Standalone pinned Palomar source](submission.zip) and [SHA-256](submission.zip.sha256)

Run the checker with no arguments to reproduce the results, or supply `--genes 120 --steps 4` to evaluate the exact mean for that case.

The relationship is Partial. The formula is exact for every \(n,k\) and its computation is fixed-parameter tractable in \(k\). A simpler description or efficient evaluation at positive event density remains open here. Wang et al. posed the question. OpenAI Codex derived the expansion and drafted the package under The-Anh Vu-Le's direction.
