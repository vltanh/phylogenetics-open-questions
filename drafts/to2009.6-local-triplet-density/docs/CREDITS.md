# Sources

- T.-H. To and M. Habib (2009), CPM, §4, p. 287. Theorems 1 and 2 give dense-input algorithms. The authors ask which relaxations of density still permit polynomial construction at every fixed level. [Proceedings](https://doi.org/10.1007/978-3-642-02441-2_25) · [Author version](https://arxiv.org/abs/0901.1657)
- M. Habib and T.-H. To (2012), *Constructing a minimum phylogenetic network from a dense triplet set*. Theorem 2 improves the dense bound. Section 6, p. 1250013-29, asks the same density question. [Journal](https://doi.org/10.1142/S0219720012500138) · [Author version](https://arxiv.org/abs/1103.2266)
- J. Jansson, N. B. Nguyen and W.-K. Sung (2006). Theorem 7 supplies nondense hardness at level one. [Journal](https://doi.org/10.1137/S0097539704446529)
- L. van Iersel, S. Kelk and M. Mnich (2009). Theorem 2 supplies nondense hardness at every fixed level at least two. [Journal](https://doi.org/10.1142/S0219720009004308) · [Author version](https://arxiv.org/abs/0712.2932)

The exact small-network backend reuses the five-taxon enumeration from the project’s `jansson2006-level1.1` package. Block finding uses depth-first search and low-link values. The paper distinguishes the cited dense and hardness theorems from the new reductions.
