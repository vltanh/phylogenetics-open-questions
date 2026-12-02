# Perfect-phylogeny haplotyping with more than two alleles

Gusfield asks for a multiallelic extension in which each diploid
genotype gives the two alleles at every site without phasing them.
We retain the prescribed ancestral haplotype and use a rooted tree
in which the vertices carrying each allele form a connected set.
[Gusfield (2002), §§1.3, 2 and §4, p. 174](https://doi.org/10.1145/565196.565218)

Select a labelled tree on the alleles at each site. Its edge splits
give binary columns that share one phase variable per original
genotype cell. The conditions for a perfect phylogeny reduce to
linear equations over the two-element field. The solver returns
both phased haplotypes and a labelled tree. With (k_c) alleles
at site (c), it tries at most (prod_{c:k_cge3} k_c^{k_c-2})
polynomial systems. This is fixed-parameter tractable in the total
number of alleles beyond two per site and gives a (3^f) factor
for (f) ternary sites.

The unrestricted problem is NP-complete even for homozygous
genotypes with a given root. The reduction uses the published
hardness of phased character compatibility. The complexity for
arbitrarily many ternary sites stays open in this package.
[Dress and Steel, Theorem 1](https://doi.org/10.1016/0893-9659(92)90026-6) ·
[Bafna et al., §2 and Theorem 5](https://doi.org/10.1089/10665270360688048) ·
[Bodlaender, Fellows and Warnow, Theorem A and §3](https://ics-archive.science.uu.nl/research/techreps/repo/CS-1992/1992-08.pdf)

## Package

- [Draft paper (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Exact implementation](checks/phase.py), [independent verification](checks/verify.py),
  and [results](checks/results.json). Run `python checks/verify.py` from
  this directory. It enumerates all phasings and labelled tree topologies
  in 3,888 exhaustive and 345 seeded cases, and checks all successful
  tree witnesses for allele connectivity and the prescribed root.
- [Draft Lean definitions](lean/GusfieldAlleleParity/Defs.lean) and
  [theorem statements](lean/GusfieldAlleleParity/Main.lean).
  Seven proof obligations are marked `sorry`. Lean and Comparator
  compilation are deferred.
- [Standalone Palomar source](palomar-source.zip) and [SHA256](palomar-source.zip.sha256).
  The archive includes the manuscript, pinned Lean and Mathlib,
  Challenge and Solution modules, Comparator configuration and statement map.

Dan Gusfield formulated the problem. Dress–Steel and Bafna et al.
supplied the compatible-split and binary phasing results. The-Anh
Vu-Le directed the catalogue research. OpenAI Codex developed the
shared-phase extension, proofs, checks and draft Lean statements.
