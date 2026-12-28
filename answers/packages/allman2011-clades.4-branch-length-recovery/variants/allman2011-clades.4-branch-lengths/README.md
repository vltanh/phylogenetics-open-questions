# Recovering long species-tree branches from gene-tree clade probabilities

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

This is a partial answer to [`allman2011-clades.4`](../../../../../questions/allman2011-clades.4.json) from [Allman, Degnan and Rhodes, Section 7](https://doi.org/10.1016/j.jtbi.2011.08.006).

For every rooted binary species-tree topology, sufficiently long internal branches give global identifiability from gene-tree clade probabilities with one sampled lineage per taxon. A competitor with arbitrary positive lengths and possible polytomies agrees in topology if the maximum discrepancy D on the true internal clades is below 1/3. The maximum discrepancy of the exponentials of negative lengths is then at most 3D.

For a true internal clade $C$, write $x_C=\exp(-\ell_C)$, and let $P_C$ be its probability in a full rooted gene tree under the multispecies coalescent. The proof computes the derivative of the smooth extension at $x=0$ by letting all but one edge length tend to infinity. The resulting derivative is $-2I/3$. The inequality $P_C\le 1-2x_C/3$ excludes distant same-topology competitors. A rooted-triple test handles competing topologies. The formal conclusion is [`CladeLengths.recovery`](lean/CladeLengths/Inverse.lean).

The threshold depends on the generating topology and is existential. Either sufficiently small edge exponentials or sufficiently high true-clade probabilities suffice. The bound is for population probabilities and exponential coordinates. Arbitrary generating lengths and multiple lineages per species remain open in general.

The [Lake manifest](lean/lake-manifest.json) pins the [forest model](https://github.com/formal-phylogenetics/lean4-phylogenetics/tree/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/MSC) and [rooted-triple proofs](https://github.com/formal-phylogenetics/lean4-allman2011/tree/25923a6679b662daaa22d7b297768c75f171b1e1/Allman2011).
