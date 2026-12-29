# Research context

[Degnan and Rhodes](https://doi.org/10.1016/j.tpb.2015.08.007) ask how large a wicked forest can be beyond five taxa and which gene trees can be anomalous for a fixed species-tree topology. Their population-history description groups the coalescent events by the populations in which they occur. For each profile of event counts, all compatible sequences of within-population pair choices have equal probability.

## Testing a topology

The [draft](docs/paper.pdf) uses unranked, labelled rooted binary topologies and one sampled lineage per species. Survival probabilities replace the unknown positive lengths. The probability of a proposed gene tree becomes a rational-coefficient polynomial. After clearing positive denominators, feasibility asks for strict signs in an open unit cube.

A finite grid bound follows by multiplying the constraints and cube walls, obtaining a bounded integer relation between this product and its derivatives, and perturbing an interior maximum. Rounding a point with a guaranteed product margin preserves every strict sign. The finiteness argument applies to one rival or to an entire proposed row. [Jeronimo, Perrucci and Tsigaridas](https://arxiv.org/abs/1112.0544) provide background on bounds for nonzero polynomial extrema.

## Counting forests

Order each split canonically and enumerate the topology list on the prescribed leaves. For each threshold, count sublists of size at least that threshold and at least two whose members all pass their simultaneous row tests. The sum of these counts capped at one is the exact rooted maximum. It involves only integer signs, counts and finite sums, with no search over real lengths.

The evaluation through eight taxa uses smaller certificates. Given a generating topology, its proposed rivals have integer gain vectors indexed by population histories. A nonnegative linear combination that is nonpositive everywhere excludes simultaneous anomalies. Through seven taxa and for fully paired eight-taxon trees, unit weights on pairs of rivals suffice. On eight unrestricted taxa, ratio tests and mixtures of more general integer weights exclude the remaining candidates. The [proof map](docs/FORMALIZATION.md) specifies which steps rely on compiled enumeration.

## Limits

The arithmetic characterization supplies no efficient general evaluation bound. It gives no simple structural description of all possible rivals. The unrooted theorem concerns the leading growth of the maximum. The recovery theorem concerns only the ordered comb construction and uses exact, independently observed gene topologies. Earlier results on consensus methods and clade identifiability are background for that comparison.
