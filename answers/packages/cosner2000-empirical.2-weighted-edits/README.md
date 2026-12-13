# Weighted signed edit distances with three independent costs

This draft advances `cosner2000-empirical.2`. For signed permutations on distinct markers and standard singleton-inclusive moves, the minimum-cost threshold problem is NP-complete and has a polynomial five-factor approximation for positive rational reversal, transposition and inverted-transposition costs. The proof covers linear and circular orders. At the reported circular weights `(1,2.1,2.1)`, the draft derives a `(21/20)(1+ε)` guarantee from Eriksen's scheme and a simpler `10/7` guarantee from exact signed reversal sorting.

The tests use signed integer words. Run `python -B checks/verify.py` from this directory. Read the [manuscript](docs/paper.pdf), [TeX source](docs/paper.tex), [source audit](docs/RESEARCH.md), and [submission notes](SUBMISSION.md).

The approximation claims concern distinct labels in the standard model. The hardness extends to the source's printed minimum moved-block length using pair dilation at equal weights. Approximation with repeated labels or literal move-size restrictions remains outside the paper.

Mary Cosner, Robert Jansen, Bernard Moret, Linda Raubeson, Li-San Wang, Tandy Warnow and Stacia Wyman posed the question. OpenAI Codex assisted with the proofs, source audit, exact checks and Lean statements under The-Anh Vu-Le's direction.
