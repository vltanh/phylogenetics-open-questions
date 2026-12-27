# Proof and verification scope

Section 5, item 6 of van Iersel et al. distinguishes tables with a unique resolution on each triple from tables that equal a network's entire displayed profile. Positive fit asks only that each observed resolution is displayed. The original binary network convention requires a nontrivial block to have at least three exits. [Original question](https://doi.org/10.1109/TCBB.2009.22)

Van Iersel and Kelk's hardness for two-tree positive-fit instances allows two observed resolutions on a triple. The universal upper level applies to every table, while the published worst-case witness uses all three resolutions on every triple. The published fixed-level reflection algorithm allows multiply resolved profiles. [Two-tree hardness](https://doi.org/10.1016/j.jtbi.2010.10.032) · [Universal upper level](https://doi.org/10.1142/S0219720009004308) · [Fixed-level reflection](https://doi.org/10.1007/s00453-009-9333-0)

| Lean declaration | Scope |
|---|---|
| `single_subprofile_eq`, `reflected_single_profile` | A complete singly resolved subprofile of another equals it. Any such switching profile inside an exactly reflecting network therefore gives the prescribed profile. |
| `sn_laminar` | Two crossing SN-sets would require distinct outgroups for an observation on a shared label and one label exclusive to each set. |
| `level_le_total_rank`, `side_bound` | Each block's reticulation count is bounded by the network total. The degree budget for a generator gives the side-count estimate. |
| `box_threshold` | The selected integer copy quotas are large enough in product for the finite-field mixing lemma. |

The manuscript proves the side-thinning and switching invariance, finite-field mixing, transfer of both optimization objectives, the probabilistic deletion bound, and the exact tree-profile criterion. The exact checks use explicit four-taxon network profiles, direct enumeration for small tables, finite-field boxes and reproducible larger lower-bound certificates. The prime decision source and the complementary exact-reflection result appear in the project catalogue. [Prime hardness](https://github.com/vltanh/phylogenetics-open-questions/pull/671) · [Exact reflection](https://github.com/vltanh/phylogenetics-open-questions/pull/639)
