# Weighting an unusually sampled locus in STAR

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

For [Allman, Degnan and Rhodes’s sampling question](https://doi.org/10.1089/cmb.2012.0101) (`allman2013.2`), average over choices of one individual per species. Prune each gene tree to the chosen leaves, suppress unary vertices and number the restricted tree by ordinary STAR. **Give the corrected locus equal weight** when its variance savings are unknown.

The [implementation](transversal_star.py) integrates over the choices using child occupancy probabilities. This costs O(M n²) arithmetic operations per locus for M individuals and n species. It gives the ordinary one-representative expected distance matrix under the multispecies coalescent, even if sampling schemes never repeat.

## Weighting guarantee

Suppose K ordinary loci sample one individual per species and one independent locus has extra individuals. For a linear contrast of the distance matrix, let V be its ordinary variance and R the variance saved by conditional averaging at the exceptional locus. At positive V, giving that locus any nonnegative weight below 1/(K+1) increases squared risk compared to equal weights. This includes dropping it. If V and R are known and the ordinary loci share the remaining weight equally, the optimal exceptional share is V/((K+1)V−KR). It can exceed equal share. Equal weights uniquely minimize worst-case risk over unknown savings.

A scalar and a common offset applied to full-tree STAR distances cannot in general recover the ordinary target, even in expectation. The [quartet calculation](docs/REPORT.md) covers arbitrary excess sampling from one species. The comparison concerns the expected matrix, which is a stronger requirement than fitting the correct topology.

## Running the estimator

Use Python with its standard library. Give one rooted binary Newick tree per nonempty line and a JSON map from individual labels to species. The examples use a duplicated sample from A.

```sh
python3 -B transversal_star.py examples/genes.nwk examples/species.json --tree
python3 -B transversal_star.py examples/genes.nwk examples/species.json --sample --seed 17 --tree
```

The default prints exact rational distances. `--float` uses approximate arithmetic. `--tree` writes the UPGMA topology to standard error. `--weights` accepts a JSON list of nonnegative locus weights. `--individual-weights` accepts a map of individual weights normalized within each species at its locus. Weights must have positive totals.

The `--sample` mode draws independent representatives. Its output has the same distribution as ordinary STAR under the common restriction law, including the behavior of the specified tie rule. Deterministic averaging instead reduces mean squared error for linear contrasts. It has no general guarantee of lower finite-sample topology error.

Every species must be represented at each locus. The argument assumes correct gene trees and a sampling design independent of the realized genealogies. See [model provenance](docs/REPORT.md) and [independent calculations](checks/VERIFICATION.md).
