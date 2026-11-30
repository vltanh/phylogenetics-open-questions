# Literature and model audit

Search date: November 29, 2026. This is a bounded literature audit, not a certification of novelty.

## Source question

Bhatt et al., *Phylogenetics in a Warm Place: Computational Aspects of the Tropical Grassmannian*, Bulletin of Mathematical Biology 88 (2026), 219. [DOI](https://doi.org/10.1007/s11538-026-01773-6), [publisher full text](https://link.springer.com/article/10.1007/s11538-026-01773-6).

- Section 4 requests biologically meaningful sampling in tropical space.
- Remark 4 describes the normalized `(a_i, 1)` matrix specialization to ultrametrics.
- Remark 5 distinguishes rational p-adic computations from the full real tropical variety.
- The discussion of iid uniform differences describes a geometric valuation marginal and comparatively balanced clustering. The broader conclusion about highly unbalanced output cannot be transferred to every distribution on normalized coordinates.

The proposal in this package is precisely iid normalized Haar measure on `Z_2`, with unary levels suppressed and branch lengths discarded. The source's random finite matrix is a separate law unless an equivalence is established. No such equivalence is used or asserted here.

## Already answered subproblems

1. Pavel Skums, *2-Adic Tree Embeddings: A Modeling and Optimization Framework for Computational Phylogenetics*, [arXiv:2610.23963](https://arxiv.org/abs/2610.23963), October 2026. Primary HTML inspected at [arXiv HTML](https://arxiv.org/html/2610.23963). Theorem 2 supplies the Haar topology probability and its PATRICIA-trie antecedent. Theorem 3 constructs beta-splitting topology distributions for `beta > −1` via random split measures, including the Yule distribution. **This positive construction is prior work, not a new solution in this PR.**
2. Harry Crane, *Consistent Markov branching trees with discrete edge lengths*, Electronic Communications in Probability 18 (2013), paper 73, [DOI](https://doi.org/10.1214/ECP.v18-2872). Section 3.6 gives the finite/infinite dislocation split at `beta = −1`; [official journal mirror](https://emis.muni.cz/journals/EJP-ECP/article/view/2872.html).
3. Bénédicte Haas, Grégory Miermont, Jim Pitman and Matthias Winkel, *Continuum tree asymptotics of discrete fragmentations and applications to phylogenetic models*, Annals of Probability 36 (2008), 1790–1837, [DOI](https://doi.org/10.1214/07-AOP377). Section 5.1 describes the beta-splitting dislocation measures, including `−2 < beta < −1`; [author PDF](https://www.math.univ-paris13.fr/~haas/AOP2008365.pdf).

## Classical ingredients credited

- Mike Steel, *Phylogeny: Discrete and Random Processes in Evolution* (2016), Proposition 3.2, [DOI](https://doi.org/10.1137/1.9781611974485): normalized labelled Yule topology probabilities.
- Sean Cleary, Mareike Fischer and Katherine St. John, *The GFB Tree and Tree Imbalance Indices* (2025), [DOI](https://doi.org/10.1007/s11538-025-01522-1): Equation (1) records the Yule mass formula; the paper treats general subtree-size extremal principles. We give an elementary proof of the increasing-product principle for self-containment and do not claim the general principle as new.
- Amaury Lambert and Tanja Stadler, *Birth–death models and coalescent point processes* (2013), [DOI](https://doi.org/10.1016/j.tpb.2013.10.002): the shared Yule/Kingman ranked-topology background and its distinction from edge lengths.
- Kerrie Mengersen and Richard Tweedie, *Rates of convergence of the Hastings and Metropolis algorithms* (1996), [DOI](https://doi.org/10.1214/aos/1033066201): general independence-sampler theory. Our finite-state flow and exact maximizing-start calculation are elementary specializations of standard theory, not a newly introduced general Markov-chain theorem.
- The labelled-caterpillar count `n!/2` is the elementary spine-order correspondence, with two permutations of the final cherry representing the same labelled nonplane tree. This classical counting bridge is explicit as a cardinality hypothesis in the stronger Lean importance corollary. The weaker one-state bound needs no counting bridge.

## Searches and outcome

Repository searches included PRs and branch refs for `bhatt2026.2`, `bhatt2026.3`, and broader tropical terms; no earlier package for this question was found. See the separate repository audit for the 286-PR/308-ref snapshot and excluded neighboring questions.

Web searches included `"Yule" "Haar" "rejection"`, `"PATRICIA" "Yule" "importance"`, `"p-adic" "Yule" "Metropolis"`, `"Haar tree" "caterpillar" ratio`, beta-splitting/PATRICIA/random-measure combinations, and the relevant theorem/source titles. Both search engines were used, and the central formulas were checked against primary documents. No previous statement of the exact Haar-to-Yule envelope and correction-cost result was found. Absence from these searches is not proof of novelty.

## Proposed contribution and open scope

The proposed contribution is the **explicit sharp all-n correction envelope for the named proposal**, complete caterpillar equality cases, and the resulting rejection, caterpillar-start independence-MH, and importance-weight cost formulas. The direct beta-splitting construction, finite-dislocation obstruction, generic tree-extremum principle, and general importance/MH theory are not new.

General evolutionary branch-length sampling, arbitrary ambient Grassmannian proposals, finite-precision corrections, adaptive algorithms, and useful broad tropical inference pipelines remain outside this Partial result.
