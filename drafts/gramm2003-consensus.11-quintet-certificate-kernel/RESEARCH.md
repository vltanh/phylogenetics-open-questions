# Source audit

Gramm's 2003 dissertation asks whether MQI has a practically relevant reduction to a problem kernel. This package provides a polynomial kernel for complete unweighted inputs and proves the safety of its optional resolution domains. The implementation's practical advantage has yet to be established. [Gramm, §6.7, question 3](https://d-nb.info/973911271/34#page=120)

- Berry, Jiang, Kearney, Li and Wareham give a global edge-cleaning algorithm that takes $O(n^4)$ time, linear in the number of quartet entries. Gramm derives the guarantee for fewer than $(n-3)/2$ errors. In this range, run the cleaner and verify any result against the budget. Otherwise the original instance already has at most $2k+3$ taxa. This is the prior size-bound argument. [Berry et al., §§2.1–2.2](https://doi.org/10.1007/3-540-48481-7_28) · [Gramm, §6.1](https://d-nb.info/973911271/34#page=103)
- Wu, You and Lin give polynomial exact solving for $k\le c n$ with any fixed constant $c$. Their running time depends on the chosen constant. [Wu, You and Lin](https://doi.org/10.1016/j.ipl.2006.05.013)
- Gramm states the five-local consistency criterion in Proposition 6.2.1, crediting Bandelt and Dress. Gramm and Niedermeier use conflicting quintets in their fixed-parameter algorithm. [Gramm, §6.2](https://d-nb.info/973911271/34#page=104) · [Gramm and Niedermeier](https://doi.org/10.1016/S0022-0000(03)00077-1)

The package's proof counts compatible completions of four entries in a quintet. The resulting resolution-specific inequality controls safe domains even outside the polynomial cleaning guarantee.
