# Source comparison and proof inventory

Gramm §8.4, pp. 153–154, defines the score using a strictly increasing position matching over a unary alphabet and asks whether a bounded search tree as in §8.2 applies, allowing structural restrictions. Section 8.2 illustrates a parameter-dependent bound rather than simply using a search with pruning. The new result treats the exact score, permits both kinds of contact order, and bounds the search by the sum of missed contacts and the number of source contact windows with more than two candidates. The deficit-only problem without the window restriction is outside the result. [Gramm's thesis](https://d-nb.info/973911271/34)

- Goldman, Istrail and Papadimitriou introduce the same ordered-graph score in §B and give examples of polynomial structural cases in §C. Their hardness result includes maximum degree one. The example here allows crossing and nesting in the same target map, so its stated property differs from a bound on degrees or a stack or queue assumption. [Goldman et al., FOCS 1999](https://doi.org/10.1109/SFFCS.1999.814624)
- Strickland, Barnes and Sokol's maximum-clique formulation already uses compatible contact correspondences. Xie and Sahinidis and Andonov, Malod-Dognin and Yanev give exact reductions and branch-and-bound. The result here derives coordinate windows from overlap deficits and uses a perfect matching on two remaining slots per contact to bound the exponential term. [Strickland et al.](https://doi.org/10.1287/opre.1040.0189) · [Xie and Sahinidis](https://doi.org/10.1089/cmb.2007.R007) · [Andonov et al.](https://doi.org/10.1089/cmb.2009.0196)
- Lokshtanov et al.'s Theorem 2 in the authors' full text solves Vertex Cover in $O^*(2.3146^{\ell})$ with $\ell$ the cover budget minus the fractional optimum. The constructed graph has a perfect matching of size $r$ and all-half assignment of objective $r$, so $\ell$ equals the remaining omission budget, even after one option is duplicated or zero-candidate contacts are removed. [Authors' full text](https://arxiv.org/abs/1203.0833) · [Published article](https://doi.org/10.1145/2566616)

The exact-ID and all-state semantic PR search found no existing package for this question in the current catalogue or previous PRs. Adjacent questions treat arc-preserving subsequences or ask for families of biological patterns. An arc-preserving common subsequence requires symmetry on induced contacts and a different objective. This result preserves only counted contacts.

The finite checks compare 15,026 threshold instances with complete enumeration of order-preserving partial injections. Of those, 7,003 have at least one source contact with more than two window candidates. The replay also verifies five explicit mixed crossing/nesting families. The replay uses its own exact but unparameterized Vertex Cover solver to check the literal reduction.

| Lean target | Unfinished proof |
| --- | --- |
| `overlap_iff_windows` | Restrict an overlap witness to the selected endpoints, count omitted vertices, and reconstruct a global increasing partial map from local agreements. |
| `window_card_bound` | Bound candidates using the two coordinate intervals and the fact that a target contact occurs once. |
| `retained_iff_cover` | Show complementarity and convert cardinal thresholds, including budgets bigger than the number of undecided contacts. |
| `slot_lp_value` | Sum the matched slot inequalities and compare with the all-half assignment. |
| `grid_contacts_sparse_and_mixed` | Check injectivity of grid coordinate pairs, the window bound and the explicit crossing and nesting witnesses. |

The polynomial preprocessing, the outer branch count, and the published branching subroutine's time bound appear in the paper. No Lean kernel verification or separate mathematical assessment is claimed.
