# From biology to finite mixtures

[The paper](paper.pdf) uses a single lineage from the hybrid taxon, labelled unranked gene-tree outcomes, both arms occupied and a fixed rooted tree. Its background is [Allman et al., Section 1](https://doi.org/10.1007/s00285-022-01838-9) and [Rhodes et al., Proposition 7.5, equation (7) and Section 7.3](https://doi.org/10.1016/j.aam.2024.102804). The internal split is ad|bc as in the proposition and its CF formulas. In the time experiment the weighted entrance at a given age combines paths to that entrance. Internal reticulation wiring can remain ambiguous.

[Definitions](../lean/FunnelLaws/Defs.lean) use finite sets of real survival values and real weights. Only the values on the set matter. The continuation functions may take arbitrary real values. The population application supplies conditional probabilities. [Proofs](../lean/FunnelLaws/Main.lean) and [the independent interface](../lean/palomar/FunnelLaws/Challenge.lean) use the following correspondence.

| Paper label | Lean declaration | Meaning |
| --- | --- | --- |
| lem:reduce | `arm_formula` | Collect the coefficients of merger and survival. |
| lem:compress | `collapse_arm` | Strict interior mean and preservation of both sums. |
| thm:law | `same_law`, `compress_law` | Equal summaries imply pointwise equality for a common continuation. |
| thm:inverse | `quartet_inverse` | For internal survival below one the complete array determines the survival and routing summary. |
| lem:push | `push_margins`, `quartet_table` | Finite pushforward commutes with mixture. Applying the conditional table yields the required CF array. |
| thm:full | `full_iff` | The converse for finite outcomes assumes the stated quartet margins of the conditional functions. |
| thm:levels | `all_levels`, `average_success` | Arbitrary positive support size on the b arm and the sum of correct-selection probabilities for normalized rules. |
| lem:ramp | `ramp_formula` | Positive scaling turns the cumulative mixture into weighted positive parts. |
| thm:times | `ramp_second`, `times_recover`, `times_stability` | Exact local inverse, equality on a common padded support and error at separated sites. |

The Kingman transition and sampling consistency, Markov interpretation of the conditional margins, network realization and clock calibration are arguments in the paper. The split in `all_levels` uses the full interval (0,1). The paper gives the smaller step for an arm of prescribed age. The graph cycle and the product-law interpretation across independent loci are outside the formal statements. The time bound is for the transformed cumulative functions on a common grid. It does not give a uniform error guarantee as the separation tends to zero.

[Reproduction](../VERIFICATION.md) includes a separate enumeration of merger histories and a check of the [manuscript references](paper_routes.tsv) against the exported Lean proof dependencies.
