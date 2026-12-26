# Controlled reconstruction checks

Run python checks/verify.py from the package root. The checker evaluates
912 matching-mask and 256 sparse-anchor error corner cases with exact
rational arithmetic, as well as the shared-leaf ambiguity and sharp
quarter and third threshold examples.

The seeded simulations used two positively weighted eight-taxon trees,
one balanced and one caterpillar. The minimum internal edge length was
0.04 and the locus sequences evolved under the rate-one symmetric
two-state model. The number of sites below is per locus. Mismatch
fractions were pooled per observed pair and corrected using the
symmetric two-state distance transform with a simulation-supplied
upper path-length bound. There were 12 repetitions per row. The
matching estimator used the known simulation lower bound on internal
edge length as its tie tolerance.

- Anchor triples observed a locus containing the reference taxon and
  one witness per internal vertex. This yields 13 observed pairs.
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
