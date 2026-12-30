# Joint inference for species trees and finite linked genealogies

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source context](docs/SOURCES.md) · [Formalization map](docs/FORMALIZATION.md) · [Verification](checks/VERIFICATION.md) · [Local checks](SUBMISSION.md)

**Claimed** for [ane2007.7](../../../questions/ane2007.7.json). A finite coalescent with recombination gives a joint posterior on the divergent population tree and the gene-to-tree map. Chromosomes carry labelled descendant sets at each locus. The transitions record each local merger so that the posterior retains the dependence between adjacent gene trees.

The prior may cover every ranked species topology. Fixed divergence ages give matrix exponentials. Independent exponential intervals between population mergers give linear systems for both the joint likelihood and the posterior Laplace transform of the ages. Rational rates and rational prior weights allow exact evaluation in the exponential case. Summing over rooted gene assignments gives posterior unrooted assignments and concordance factors.

The model takes one contemporaneous sample per species, known ordered loci without internal recombination, no migration and symmetric binary sites with independent ancestral signs. A pair of bits per site can use simultaneous toggles. The homogeneous-clock identification result concerns population moments at a fixed dated tree. The finite inference method can be expensive for large alignments.

For a linked trio, the [fixed-age calculation](checks/verify.py) and [continuous-age calculation](checks/exact.py) compare posterior support with analytic one-locus predictions. With exponential age increments, the species cherry most supported by the data has posterior mass about 0.4851, while the expected fraction of genes carrying it is about 0.5550.

The [standalone archive](palomar-source.zip) contains the proof sources, manuscript and checks. The public proof targets are AI reviewed and Lean verified. The comparison uses Lean, verified Con-Ron and NanoDa.
