# Exact moments of the mean and total Fusco–Cronk indices

The Yule mean at five leaves is $5/12$ for the ordinary tree mean and $3/8$ for the corrected tree mean. These values correct two assertions in Proposition 17.10 of *Tree Balance Indices*. Marking each tree by its eligible-node count gives exact means and variances of the ordinary and corrected totals and tree means under both the Yule and uniform models.

[Manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex) · [Palomar metadata](lean/palomar/IMoments/formalization.yaml) · [Standalone archive](submission.zip)

Run `python3 checks/moments.py 5 --corrected` to obtain expectation `3/8` and variance `5/32`. Use `--model uniform` for uniform labelled trees and `--statistic total` for the additive index.

The Lean project verifies the five-leaf values, root moments, marked recurrences, extraction of both moments, the eligible-node lower bound and the corrected Yule total expectation. Build it with `cd lean && lake build`. The manuscript proves the Yule rates and the uniform quadratic-mean limit.

The-Anh Vu-Le directed the research. OpenAI Codex contributed the mathematical argument, completed the finite Lean proofs and checked the source claims. [Apache-2.0](LICENSE)
