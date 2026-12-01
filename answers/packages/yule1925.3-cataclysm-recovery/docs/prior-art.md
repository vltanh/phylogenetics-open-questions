# Repository and literature audit (2026-11-30)

Question: yule1925.3, original paper pp. 59–60. The catalogue had no known solution or linked work at selection. The full questions.tsv returned 6,600 lines including header; filtering theoretical/open rows with empty known, drafts and works yielded 3,178 candidates. No restriction to a particular hub was supplied. Search in repository PRs (all states), branches, and research/pull-requests/question-paths.tsv for yule1925 returned no matches; the catalogue entry is distinct from other studies of Yule trees. Concurrent PR activity means this is a snapshot, not an exclusive reservation.

Primary source: G. U. Yule, 1925, [original scan pp. 59–60](https://pdodds.w3.uvm.edu/files/papers/others/1925/yule1925a.pdf#page=40). The problem specifies independent species survival followed by evolution, with the model's genus birth rate proportional to genus count. It concerns finite-time expected-frequency formulas, including primordial genera, not just the infinite-time Yule–Simon law.

Prior work:
- [Reed and Hughes 2007](https://doi.org/10.1186/1742-4682-4-12), *Theoretical size distribution of fossil taxa: analysis of a null model*. Uses a new-genus formation rate proportional to species count, not the original genus count. Discusses partial species-level extinction as an extension; its main catastrophe model is distinct.
- [Lambert 2025](https://pmc.ncbi.nlm.nih.gov/articles/PMC11867158/), *Ages, sizes and (trees within) trees of taxa and of urns, from Yule to today*. Theorem 3.1 proves age/size laws for the original Yule model; Remark 3.8 discusses shocks that kill entire genera. These are credited, and standard geometric and age-mixture identities are not claimed as new.
- [2025 centenary review](https://pmc.ncbi.nlm.nih.gov/articles/PMC11867152/), *Reading Yule in light of the history and present of macroevolution*, discusses Yule's extinction assumptions and empirical fitting.

Search terms included Yule 1925 cataclysm genus size distribution, independent binomial thinning, mass extinction recovery, post-cataclysmic distribution, and Lambert 2025. No exact matching species-level recovery formula was located in the retrieved works. The formula can be derived from standard first moments and generating functions; it may be implicit in broader branching-process theory. A novelty claim beyond the targeted search is not warranted. The formula answers the original finite-age model. The two related drafts linked below extend recovery to arbitrary positive-integer initial laws. Historical priority remains unestablished.

- [Exact recovery](../variants/yule1925.3-exact-recovery/)
- [Post-cataclysm generating function](../variants/yule1925.3-post-cataclysm-pgf/)

Out of scope: fitting no-catastrophe parameters to the shocked distribution (yule1925.2), arbitrary species-dependent survival, nonconstant within-epoch rates, and expectation of the empirical random ratio. The [README](../README.md) records the local Lean build, axiom audit, and formal scope.
