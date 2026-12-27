# When indel rates vary along a protein

`kishino1990.1` · [Kishino, Miyata and Hasegawa, pp. 154–155 and 157–158](https://doi.org/10.1007/BF02109483) · [Question](../../../questions/kishino1990.1.json)

A variable stretch records which taxa have it. A substitution column records amino acids and contributes the probability that the binary pattern was constant. Both signs count toward that probability.

The [draft](../../../answers/packages/kishino1990.1-stretch-rates/docs/paper.pdf) uses the sequence order of these reports to let a hidden indel rate persist across neighboring stretches. The likelihood sums over all class paths on each candidate tree. Supplied annotations can also change the rate scale by position. Stretch boundaries and the order of reports are inputs.

## What can be inferred from a pair

For a pair of taxa record one when a stretch separates them and zero otherwise. In the unannotated model with at most $K$ classes, positive persistence and positive variance of the class disagreement probabilities, the population law through length $2K-1$ determines persistence, the rate distribution and pair distance under mean-rate normalization. Shorter binary records need not distinguish different mixtures. This is a population result. It gives no guarantee for a single finite alignment.

[The literature note](../../../answers/packages/kishino1990.1-heterogeneous-indels/README.md) distinguishes binary reporting from generating whole alignments. Section 5 of the draft gives a marginal likelihood recurrence for GeoPIP that includes segments with no observed columns.

[Proofs and checks](../../../answers/packages/kishino1990.1-stretch-rates/README.md) · [Scope](../../../relationships/kishino1990.1--answer--kishino1990.1-stretch-rates.json)
