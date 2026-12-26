# Source audit

Gramm's 2003 dissertation asks whether MQI has a practically relevant reduction to a problem kernel. This package provides a polynomial kernel for complete unweighted inputs and proves the safety of its optional resolution domains. The implementation’s comparative practical advantage is unmeasured. Its exact theoretical kernel equivalence, polynomial runtime and resolution safety are established; no empirical benchmark is imposed as an additional mathematical requirement. [Gramm, §6.7, question 3](https://d-nb.info/973911271/34#page=120)

- Berry, Jiang, Kearney, Li and Wareham give a global edge-cleaning algorithm that takes $O(n^4)$ time, linear in the number of quartet entries. Gramm derives the guarantee for fewer than $(n-3)/2$ errors. In this range, run the cleaner and verify any result against the budget. Otherwise the original instance already has at most $2k+3$ taxa. This is the prior size-bound argument. [Berry et al., §§2.1–2.2](https://doi.org/10.1007/3-540-48481-7_28) · [Gramm, §6.1](https://d-nb.info/973911271/34#page=103)
- Wu, You and Lin give polynomial exact solving for $k\le c n$ with any fixed constant $c$. Their running time depends on the chosen constant. [Wu, You and Lin](https://doi.org/10.1016/j.ipl.2006.05.013)
- Gramm states the five-local consistency criterion in Proposition 6.2.1, crediting Bandelt and Dress. Gramm and Niedermeier use conflicting quintets in their fixed-parameter algorithm. [Gramm, §6.2](https://d-nb.info/973911271/34#page=104) · [Gramm and Niedermeier](https://doi.org/10.1016/S0022-0000(03)00077-1)

The package's proof counts compatible completions of four entries in a quintet. The resulting resolution-specific inequality controls safe domains even outside the polynomial cleaning guarantee.


## Theoretical scope decision

The source asks for a practically relevant problem kernel without defining
a numerical performance criterion. The complete theoretical preprocessor
is classified **Claimed**. It returns an equivalent original-format MQI
instance on at most max(5,2k+3) taxa, with fixed decisions encoded at
parameter zero, and supplies safe domains at all budgets. Missing
comparative experiments alone do not leave the mathematical result
partial. The prior size bound remains credited rather than claimed new.

There is a concrete limitation: for k>=n-3, each domain inequality holds
automatically, since n-4+1<=k and vote counts are nonnegative. Every
resolution survives and the rule supplies no pruning. Large-budget input
is already bounded in taxa by the parameter. The implementation’s adapter
makes the stated original-format packaging explicit, including the
five-taxon budget-zero NO instance. The maximum bound must retain the
constant 5 term at k=0.

December 1, 2026 replay preserves the existing mathematical proofs and
original vote implementation, verifies NanoDa and Lean kernels, and adds
enforcing whole-library audits and standalone artifacts. See
[docs/VERIFICATION.md](docs/VERIFICATION.md) for measured evidence and the
formal model boundary.
