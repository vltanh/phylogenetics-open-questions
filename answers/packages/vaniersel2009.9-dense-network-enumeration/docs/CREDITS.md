# Primary sources and code reuse

- Van Iersel et al., 2009. Section 2 specifies the network class; §5, item 4, p. 678 asks for all level-two witnesses. [Publisher](https://doi.org/10.1109/TCBB.2009.22) · [Author version](https://arxiv.org/abs/0707.2890)
- Van Iersel and Kelk, 2011, Theorems 3 and 4. The first enumerates simple fixed-level networks for dense input. The second concerns reflection. [Publisher](https://doi.org/10.1007/s00453-009-9333-0)
- To and Habib, CPM 2009, Theorems 1 and 2. Habib and To, 2012, Theorem 2. These cover general dense feasibility and optimization for each fixed cap. [Conference](https://doi.org/10.1007/978-3-642-02441-2_25) · [Journal](https://doi.org/10.1142/S0219720012500138)
- Jansson, Nguyen and Sung, Lemma 7, on laminar SN-sets; Gambette, Berry and Paul on rooted binary generators. [SN-set method](https://doi.org/10.1137/S0097539704446529) · [Generator structure](https://doi.org/10.1007/978-3-642-02441-2_24)
- The finite generator code, switching tests and small independent oracle adapt project code from the earlier signed counter. The dense subset families and ranked enumeration are new. [Earlier package](https://github.com/vltanh/phylogenetics-open-questions/pull/634)

## Related questions already answered in print

| Rows | Original formulation checked | Published answer |
|---|---|---|
| `jansson2006-level1.3`, `vaniersel2009.3`, `vaniersel2009-uniqueness.5` | Jansson–Sung §5 p. 68, van Iersel et al. §5 p. 678, van Iersel–Kelk–Mnich §7 p. 620. All ask for feasibility of positive dense triplets at each fixed level. | To–Habib Theorem 1 solves feasibility and returns a network. Its cap is fixed and extra displayed triplets are permitted. |
| `vaniersel2011.3`, `vaniersel2011.4` | Van Iersel–Kelk §1 p. 210 and §6 p. 234 distinguish finding a general level-three witness and minimizing its total reticulations. | To–Habib Theorem 2 and Habib–To Theorem 2 give polynomial algorithms for both tasks at each fixed cap, including cap three. |
| `to2009.4` | To–Habib §4 p. 287 requests a better general running-time bound. | Habib–To’s introduction explicitly compares its Theorem 2 to the conference optimization theorem. The factor in n improves from n^(3k+1) to n^(floor(4k/3)+1), with the common factor in the number of triplets unchanged. |

These published resolutions concern construction or optimization of a witness. The new algorithm adds counting, access by rank and enumeration of all witnesses. The structural characterization of every network defined by its own full positive triplet set (`vaniersel2009-uniqueness.1`, §4 p. 605) remains a separate question. The algorithm above decides that property for a specified network and any fixed cap by counting competitors on its full positive profile.

[Jansson–Sung](https://doi.org/10.1016/j.tcs.2006.06.022) · [Van Iersel–Kelk–Mnich](https://doi.org/10.1142/S0219720009004308) · [To–Habib](https://doi.org/10.1007/978-3-642-02441-2_25) · [Habib–To](https://doi.org/10.1142/S0219720012500138) · [Van Iersel–Kelk](https://doi.org/10.1007/s00453-009-9333-0)
