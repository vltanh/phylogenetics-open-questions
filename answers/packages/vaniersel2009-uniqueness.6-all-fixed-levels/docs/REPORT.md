# Proof and verification scope

Van Iersel, Kelk and Mnich ask about APX-completeness at positive fixed levels in Section 7. Their Theorem 1 uses the frame at the left of Figure 5 for levels at least two, and Figure 6(b) supplies the level-one frame. Theorem 3 proves ordinary NP-hardness for dense inputs. Byrka et al. give tree APX-completeness. The project level-one construction uses common anchors. [Original article](https://doi.org/10.1142/S0219720009004308) · [Tree result](https://doi.org/10.1016/j.jda.2009.01.004) · [Level-one construction](https://github.com/vltanh/phylogenetics-open-questions/pull/203)

| Lean declaration | Scope |
|---|---|
| `frame_marker_count`, `private_label_injective`, `public_private_disjoint` | The marked generator has the stated number of taxa and the private identifiers are disjoint across gadgets and from public taxa. |
| `expander_replication_bound`, `outer_charge` | The published spectral bound supplies enough expansion for five guard copies to pay for every index outside the largest good component. |
| `affine_optimum_given_transfers` | Given the repair and graph construction, the exact score optima differ by the prescribed guard baseline. |

The manuscript proves the saturated frame lift, synchronization and comparison rules, bounded occurrence and polynomial reduction. It uses the published expander spectrum and cubic Vertex Cover hardness. The checker uses actual directed marked graphs and switchings to verify finite cases in the guard construction and independently checks the reduction's finite arithmetic and source examples. [Expander bound, Theorem 8.2](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/HLW06/hlw06.pdf) · [Vertex Cover hardness](https://doi.org/10.1016/S0304-3975(98)00158-3)
