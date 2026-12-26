# Selection and prior-art ledger

Search completed 29 November 2026. Selection: `omeara2010.4`, a theoretical question from 2010 in **Rooting, branch lengths, support and general methods**. The exact split oracle is a directly relevant and finite target, with both a hardness result and an implementable algorithm. Status is **Partial**, with **Claimed** results pending review.

## Repository exclusion audit

Base: `0960bcc7ac47dc7e28b8be676aaefecac5665507` of `vltanh/phylogenetics-open-questions`.

- Parent-agent audit covered all-state pull requests, titles/bodies, commit messages, and **12,145 unique text blobs across all fetched refs**.
- A separate path scan initially covered **308 remote refs**; the parent refresh covered **333 refs** and found no selected-question noncatalogue hits in 8,682 md/tex/lean/txt/tsv historical blobs.
- Searches included `omeara2010`, O'Meara/O’Meara, nonparametric delimitation, species splitting, and the equivalent objective terminology; no prior approach was found outside the catalogue.
- The latest-PR refresh through PR #298 found no selected-question conflict.
- Other results concerning Minimum Duplication Bipartition are credited as prior literature; renaming them would not make a new answer.

The audit is bounded by accessible repository and PR history at the recorded time. It is not a claim about inaccessible unpublished work.

## Primary sources and outcome

| Source | What was checked | Effect on this contribution |
|---|---|---|
| [O'Meara 2010](https://doi.org/10.1093/sysbio/syp077), [open article](https://pmc.ncbi.nlm.nih.gov/articles/PMC5841455/) | Original score, strong duplications, missing genes, neutral lookup, default weight/cutoff, split-move question; especially pp. 62–64 and 69–70 | Defines the target and its scope. Exact neutral probability replaces the simulated table. |
| [Author Brownie source](https://github.com/bomeara/brownie/tree/3b1f060492da05b7d5d78086268b744b5bc56287) | `brownie.cpp`, `GetTripletScore`, `ComputeTripletCost`, `PrepareTreesForTriplet`, `GetGTPScoreNew` | Confirms common-observed-label comparison and species-root duplication. Reveals the species-specific denominator under missingness. The continuation now covers it by a polynomial-padding hardness reduction. |
| [CRAN RBrownie source](https://github.com/cran/RBrownie/tree/d6317d1f7980ebb65bd2bfc5a6e80a69c501849c) | Independent source distribution of the same score machinery | Corroborates implementation boundary; no execution or build claimed. |
| [Ouangraoua–Swenson–Chauve 2011](https://doi.org/10.1089/cmb.2011.0108), [author PDF](https://www.cecm.sfu.ca/~cchauve/Publications/JCB_RCG10.pdf) | Minimum Duplication Bipartition and 2-approximation | Duplication-only splitting is already studied. We abandoned that route as a standalone novelty claim. |
| [Complexity insights of the Minimum Duplication problem](https://www.sciencedirect.com/science/article/pii/S0304397514001315) (2014) | Colored-hypergraph-cut formulation and bounded-depth algorithm | Further prior art for duplication-only objectives; not evidence for the combined-score result. |
| [Chandrasekaran–Xu–Yu, Hypergraph k-Cut in Randomized Polynomial Time](https://chaoxu.prof/files/papers/hypergraph-k-cut-journal.pdf) | Weighted hedge-cut algorithm of bounded span | Existing powerful cut machinery means duplication-only complexity should not be casually labeled open. Not claimed here as an original algorithm. |
| [Zhang–Cui 2010](https://doi.org/10.1007/978-3-642-15294-8_25) | Abstract describing efficient deep-coalescence species assignment and integration into O'Meara search | Partially addresses related search improvements under another objective. Full chapter was not retrieved; no detailed claim about its proof is made. |
| [Fujisawa–Aswad–Barraclough 2016](https://doi.org/10.1093/sysbio/syw028), [full article](https://pmc.ncbi.nlm.nih.gov/articles/PMC4997007/) | Bayesian rooted-triplet score and dynamic program over a fixed guide tree | Answers a related constrained-search problem, not arbitrary splits under this score. Explicitly credited in paper and PR summary. |
| [Garey–Johnson–Stockmeyer 1976](https://doi.org/10.1016/0304-3975(76)90059-1) | NP-completeness of **simple unweighted** Max Cut | External starting theorem for the reduction, not a new or Lean-formalized result. |
| [Ford–Fulkerson 1956](https://doi.org/10.4153/CJM-1956-045-5), [Edmonds–Karp 1972](https://doi.org/10.1145/321694.321699) | Standard nonnegative-capacity minimum-cut machinery | External algorithmic ingredient. Residual construction is proved here; max-flow theory itself is not new. |

Search queries combined the original paper title, O'Meara/Brownie/nonparametric delimitation, optimal species splitting, split moves, NP-hardness, rooted triplets, duplication bipartition, and min-cut. Both search engines were used, with the stronger engine used to verify primary coverage. Searches did not reveal the present default-weight combined-score reduction. A citation search cannot establish absolute novelty.

## Modeling resolutions

1. **What labels enter the neutral lookup?** Source prunes to overlapping leaves and indexes the null table by `ntaxincommon`. Thus identical three-tip comparisons use three observed labels even if their assigned species has many globally observed samples.
2. **Do species-root duplications count?** Source marks a mixed child as already containing a speciation, and counts an equal-LCA parent as a strong duplication. For `((A,B),A)`, the root event counts; terminal homogeneous events do not.
3. **Which denominator?** The mathematical expression divides by total input loci. Inspected source computes represented loci separately per species. The first reduction and cut solver use total loci. The second, padded reduction proves default-weight hardness for represented loci too. Both use exact neutral probabilities, with no claim about finite-precision software execution.
4. **Which probability?** The mathematical null is exact `1/3`. Finite Monte Carlo lookup values are not assumed to equal it.
5. **Locus repeats:** Same-topology copies are distinct independent loci, not duplicated records of one observation. Their unordered-pair count is `choose(r,2)`.
6. **Source direction:** The result establishes the difficulty of an exact local search move and provides a restricted exact oracle; it does not claim that NP-hardness supplies the empirical heuristic requested by itself.

## Routes explored and parked

- **Duplication-only split optimization:** parked as a novelty target because related bipartition/cut algorithms are established literature.
- **Symmetric three-topology hyperedge gadget:** produced a variable-weight Property-B reduction. Replaced by the stronger two-locus Max-Cut reduction at default weight; no need to inflate the submission with a weaker theorem.
- **Other O'Meara IDs:** nonbinary reconciliation and statistical delimitation directions have extensive later literature. No separate result is claimed without a narrower verified gap.
- **Species-dependent denominator:** the original exact optimum formula does not transfer. The continuation closes this gap using `m²+1` disjoint padding edges: denominator variation is smaller than the gap between consecutive uncut counts, and a low threshold forces clone agreement. This yields default-weight NP-completeness for represented loci with exact neutral probabilities.

## Next target

The denominator-sensitive hardness target is now completed for triplet input. Next targets are larger gene trees and practical moves in general species trees; benchmark the total-locus negative-edge-cover oracle in the original search. The represented-locus reference oracle is exponential. No empirical performance evidence is claimed.

A refreshed screening of all 43 theoretical rows explains why this substantive extension was prioritized over a shallow new package; see [selection and remaining leads](docs/SELECTION_AND_REMAINING.md).
