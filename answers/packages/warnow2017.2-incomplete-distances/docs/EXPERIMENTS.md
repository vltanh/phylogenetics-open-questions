# Controlled reconstruction checks

Run `python3 checks/verify.py` from the package root. The deterministic checks use exact rational arithmetic. On quartets they try each missing matching and the corners of an error box just below the applicable threshold. On the sparse examples they verify the midpoint ambiguities and distinguish a covered competitor from an uncovered one.

The six-taxon checks construct every binary hierarchy on the leaves other than the reference taxon. For each hierarchy they exercise every matching mask and every minimal anchor cover. They compare the returned clades with the original hierarchy, check exact lengths in the noiseless case and test the height, internal-edge and pendant-edge bounds under signed perturbations. Exhausting masks on these examples does not exhaust the possible noise values.

The [estimators](../checks/reconstruct.py) accept a dictionary keyed by ordered pairs with the smaller label first. `matching_topology` takes a lower bound on the internal lengths as its tolerance. `anchored_tree` records binary merges and clipped edge lengths with linear output size. `anchored_topology` materializes the sets of leaves in each clade, which can require quadratic output size. Either procedure can abstain outside its coverage conditions.

The function `certified_topology(taxa, distances, anchor, epsilon)` interprets its numeric inputs as exact rationals. It returns the labels and merges if every internal height difference exceeds three times the error budget. Missing anchor distances, disconnection or failure of a strict gap test give `None`. The certificate concerns every fitting positive binary tree and makes no assertion of existence. The checks include equality, a noisy anchor edge with negative raw length and signed perturbations below the one-sixth threshold.

## Controlled sampling

The seeded simulations used two positively weighted eight-taxon trees,
one balanced and one caterpillar. The minimum internal edge length was
0.04 and the locus sequences evolved under the rate-one symmetric
two-state model. The number of sites below is per locus. Mismatch
fractions were pooled per observed pair and corrected using the
symmetric two-state distance transform with a simulation-supplied
upper path-length bound. There were 12 repetitions per row. The
matching estimator used the known simulation lower bound on internal
edge length as its tie tolerance.

- The anchor design used a locus containing the reference taxon and
  a witnessing pair for each internal vertex. This yields 13 observed pairs.
- Paired exclusion loci observed one chosen member of each of four
  disjoint pairs. All sixteen choices were included, yielding all
  pair distances except the four paired exclusions.

| Tree | Locus coverage | Sites per locus | Exact topologies / 12 | Abstentions / 12 |
|---|---|---:|---:|---:|
| Balanced | Anchor triples | 160 | 2 | 0 |
| Balanced | Anchor triples | 5,120 | 12 | 0 |
| Balanced | Paired exclusion | 80 | 0 | 12 |
| Balanced | Paired exclusion | 5,120 | 11 | 1 |
| Caterpillar | Anchor triples | 160 | 3 | 0 |
| Caterpillar | Anchor triples | 5,120 | 12 | 0 |
| Caterpillar | Paired exclusion | 80 | 0 | 12 |
| Caterpillar | Paired exclusion | 5,120 | 10 | 2 |

The two masks use different numbers of loci and observations per
pair. These trials illustrate their separate recovery guarantees and
remaining error under limited data. Benchmarking against PhyD*,
BioNJ*, FastME completion and pooled gene-tree distances remains open.
