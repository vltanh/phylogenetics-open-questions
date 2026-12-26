# Exact extremal Colijn–Plazzotta ranks

The manuscript gives exact floor formulas for the smallest and largest binary Colijn–Plazzotta ranks at each leaf count. It also gives a separate finite multinomial expression based on the bits of the leaf count, and an automaton for the minimum modulo any fixed odd modulus. [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex)

Lean proves the extremal rank recurrences from the binary-tree enumeration, with attaining trees. It verifies the quadratic escape limit, the all-index rounding gap, the floor identities and additive error bounds from the published asymptotic scale hypotheses, and the exact residue-pair invariant. The finite coefficient sums and the construction of the published scales are treated in the manuscript and the cited sources. [Formal scope and source review](docs/REPORT.md) · [Credits](docs/CREDITS.md)

Run `python checks/extrema.py` for the exact arithmetic checks. Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/` to build and audit the proofs.
