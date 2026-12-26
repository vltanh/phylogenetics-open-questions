# Perfect-phylogeny haplotyping with more than two alleles

Each diploid genotype supplies an unordered pair of alleles at every site. The ancestral haplotype is specified, and each allele class is connected in the rooted tree. A tree on each site's alleles gives a collection of binary edge splits. Their compatibility is expressed by linear equations over the two-element field, with one shared phase variable per original genotype cell.

Enumerating the allele trees gives an exact algorithm that returns phased rows and a labelled tree. For total excess allele count $K$, it tries at most $(K+2)^K$ systems. The unrestricted problem is NP-complete even when every genotype cell is homozygous. The complexity with arbitrarily many ternary sites remains open under these results.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact solver](checks/phase.py), [labelled-tree replay](checks/verify.py) and [fixed-phase replay](checks/independent.py)
- [Lean scope and replay](LEAN.md) and [standalone source](palomar-source.zip)

Dan Gusfield formulated the question. Dress and Steel supplied the compatible-split characterization. Bafna, Gusfield, Lancia and Yooseph supplied the binary parity method. [Gusfield (2002), Section 4](https://doi.org/10.1145/565196.565218) [Dress and Steel, Theorem 1](https://doi.org/10.1016/0893-9659(92)90026-6) [Bafna et al., Section 2](https://doi.org/10.1089/10665270360688048)
