# The ordinary RF endpoint of capped posterior estimation

Huggins and colleagues use half the symmetric difference of split sets. Their Discussion proposes loss `min(d_RF, K)` for a positive ceiling. When that ceiling covers every distance from an admissible decision to a tree with positive posterior weight, the risk equals the ordinary RF risk. [Huggins et al., Discussion, p. 538](https://doi.org/10.1093/sysbio/syr021)

For unrestricted actions, expectation of the squared loss on each split coordinate reduces the problem to rounding each split frequency. The strict-majority splits are compatible and realize a minimizing tree. Splits at exactly half posterior mass have equal coordinate risk either way. A selection of tied splits must still form a tree with the strict-majority splits. [Huggins et al., Consensus Trees, p. 532](https://doi.org/10.1093/sysbio/syr021)

When both input trees and the required decision are binary, McMorris and Steel show that deciding whether the ordinary total RF loss is at most a given integer is NP-complete. Their Lemma 2 uses the fixed number of nontrivial splits in a binary action. Multiplying all distances and thresholds by two changes only the unit of the decision objective. [McMorris and Steel, Lemma 2 and main theorem](https://doi.org/10.1007/978-3-642-51175-2_14)
