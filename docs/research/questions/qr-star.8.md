# Rooting with paired gene distances

A paired-distance vote uses estimated gene-tree lengths to locate the root on a supplied unrooted species topology. Under the multispecies coalescent with population-specific rates and a shared additive locus effect, the method has finite risk bounds and uses logarithmically many triplet queries. Two exact gene metrics suffice with high probability as incomplete lineage sorting vanishes, while topology observations alone can require exponentially many loci. In a controlled sequence experiment the pooled vote improves exact recovery over QR-STAR, including at low lineage sorting discordance.

The estimator uses estimated gene-tree branch lengths and needs no distance-error tolerance for its nearest-contrast votes. The benefit depends on the data. On the high-ILS S201 simulations, QR-STAR has higher exact success and pooled voting has slightly lower mean normalized clade error. The analysis assumes a correct unrooted species topology and allows a shared additive locus effect. Exact unrooted species substitution lengths alone give only chance minimax success with unknown population rates.

[Paper](../../../answers/packages/qr-star.8-paired-metric-rooting/docs/paper.pdf) · [Proof map](../../../answers/packages/qr-star.8-paired-metric-rooting/README.md) · [Sources](../../../answers/packages/qr-star.8-paired-metric-rooting/docs/SOURCES.md)
