# Original problems and prior results

| Catalogue row | Formulation and outcome |
|---|---|
| `vaniersel2009-uniqueness.4` | Van Iersel–Kelk–Mnich §7 p. 620 asks for an exact level-two construction with reasonable running time. Theorem 3 gives a singly exponential construction and the program returns an optimal graph. Timings concern small signed instances. |
| `vaniersel2009-uniqueness.2` | The same section asks to improve O(m4ⁿ) of Theorem 4. Theorem 2 uses O(4ⁿ+m) score and address operations and O(3ⁿ) working words. The exponential base is unchanged. |
| `vaniersel2009-uniqueness.3` | The same section cites Wu’s exact tree algorithm. Lemma 1 and Theorem 2 give O(3ⁿ+m) time and O(2ⁿ) space. The claimed faster preprint arXiv:0901.3299 was withdrawn due to an error. |
| `vaniersel2009.13` | Van Iersel et al. §5 p. 679 item 7 proposes confidence scores and exclusion. Byrka et al. treat rational nonnegative weighted coverage. He et al. handle disjoint forbidden triplets on unrestricted networks and give a signed galled-network bound. Theorem 3 and Corollary 4 give exact signed optimization with simultaneous hard cells at every fixed cap. |
| `jansson2006-level1.4` | Jansson–Sung §5 p. 68 proposes optimizing the number of compatible triplets. Van Iersel–Kelk–Mnich Theorem 4 answers the exact question. Jansson–Nguyen–Sung §4 and Byrka et al. give approximation results. Two-exit galls in the earlier degree convention have the same displayed triplets as a binary join of their children. |

The generator list and marked switching routine adapt the earlier signed counter. Its counting objective and the dense enumeration algorithm differ from weighted reconstruction. The prior full-triplet optimization exploits complete symmetry of the input, and the earlier hardness work includes distinct unit-weight galled instances. [Signed counter](https://github.com/vltanh/phylogenetics-open-questions/pull/634) · [Dense enumeration](https://github.com/vltanh/phylogenetics-open-questions/pull/644) · [Full-input extremum](https://github.com/vltanh/phylogenetics-open-questions/pull/51) · [APX-completeness at level one](https://github.com/vltanh/phylogenetics-open-questions/pull/203)

The original fixed-cap definitions and exact level-one theorem are in the 2009 article. The 2004 exact algorithm optimizes a binary tree. The withdrawn preprint has a public notice. [Van Iersel–Kelk–Mnich](https://doi.org/10.1142/S0219720009004308) · [Wu](https://doi.org/10.1023/B:JOCO.0000021936.04215.68) · [Withdrawal](https://arxiv.org/abs/0901.3299)

Sources on confidence, hard exclusions, the original level-one question, and earlier approximation are listed here. [Van Iersel et al.](https://doi.org/10.1109/TCBB.2009.22) · [He et al.](https://pubmed.ncbi.nlm.nih.gov/16568542/) · [Jansson–Sung](https://doi.org/10.1016/j.tcs.2006.06.022) · [Jansson–Nguyen–Sung](https://doi.org/10.1137/S0097539704446529) · [Byrka et al.](https://doi.org/10.1016/j.jda.2009.01.004)
