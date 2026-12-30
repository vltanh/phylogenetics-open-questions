# Parameter choices in Gramm's haplotype questions

[Gramm, Section 10.1.2](https://d-nb.info/973911271/34) distinguishes removal of fragments, SNP positions and entries (p. 171) and asks about gaps within fragments (p. 173). Rows assigned to the same haplotype must agree at their shared observed positions. A missing symbol supplies no information. The assignment need not use every haplotype.

## Removal budgets

For `gramm2003-consensus.32` the [paper](docs/paper.pdf) reduces each separate removal budget to vertex deletion for bipartiteness. At budget `k`, replacing a protected vertex by `k+1` copies leaves a full protected layer in any feasible solution. The resulting graphs are polynomial in the input size after trivial budgets are handled. [Reed, Smith and Vetta](https://doi.org/10.1016/j.orl.2003.10.009) supply the fixed-parameter algorithm for Odd Cycle Transversal.

* For fragments the vertices are the rows. Conflict at any observed locus forbids sharing a color.
* For SNPs the deletable vertices are columns. A mixed column relates assignments by the parity of the observed alleles. A monomorphic column permits both groups to carry the same allele. Enforcing parity there could reject a feasible matrix.
* For entries the fragment graph of [Fouilhoux and Mahjoub](https://doi.org/10.1007/s10589-010-9355-1) uses protected row anchors and deletable observed cells. An independent argument for entries combines the equality of erasure and correction budgets with [Bonizzoni et al., Theorem 6(2)](https://ir.cwi.nl/pub/23766/23766D.pdf).

## Internal gaps

For `gramm2003-consensus.33` the entry reduction allows arbitrary gaps. With only gap size as parameter, [Cilibrasi et al.](https://doi.org/10.1007/s00453-007-0029-z) give the hardness input, NP-hardness of error correction on gapless rows. Correction and erasure have the same attainable budgets on that input.

The obstruction persists when every fragment has to be noncontiguous. Discard empty rows, retain each original observation in the last slot of a block of width three and put zeros in its auxiliary slots except for the middle slot of the first observed block. Keep each unobserved block empty. Every row has a single internal missing position. Auxiliary observations can be fit at zero cost by both haplotypes. Projecting any feasible erasure to the last slots gives an erasure of no greater cost. Thus neither the maximum internal missing count per row nor the longest internal run of missing positions alone admits an XP algorithm unless P = NP. Total fragment length is a separate parameter.

## Scope

The reductions and cost comparisons are [formal statements](docs/theorem-map.tsv). The published algorithms, their running times, the graph size bounds and the starting NP-hardness theorem are external to Lean. The weighted equivalence does not imply the cited algorithms apply to arbitrary ploidy or weights.
