# Exact moments of the B₁ tree balance index

Fischer et al. ask for the expectation and variance of the B₁ index under the Yule and uniform phylogenetic (PDA) tree laws. The recurrence computes all four quantities exactly at any positive leaf count. It tracks subtree height jointly with the two raw score moments and omits the root’s reciprocal height. [Survey, p. 109](https://doi.org/10.1007/978-3-031-39800-1_10)

Run `python checks/moments.py yule 30` or use `pda` for the uniform law. The implementation uses cubic arithmetic time and linear working space. [Exact algorithm](checks/moments.py)

Lean proves the recurrence, moment readout, exact fringe means, convergence of the mean per leaf under both laws, and the series truncation bounds. It also checks the six-leaf witness values and the width-to-toll inequality used in the fluctuation argument. The manuscript gives the rational computations that separate the slopes, the full conditional variance argument, and the Gaussian and classifier results using published limit theorems. [Manuscript](docs/paper.pdf) · [Lean proofs](lean/BOne)

Run `lake build` from `lean/` with the pinned toolchain. Lean, NanoDa, and verified Con-Ron accepted all 17 listed targets. [Formalization metadata](lean/palomar/BOne/formalization.yaml) · [Source archive](submission.zip)
