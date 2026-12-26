# Research note for rivas2008.1

Rivas and Eddy identify multi-residue indels as a source of column
dependence. Their Discussion, p. 18, proposes relaxing column
independence and gives context-dependent substitution and residue
models as examples. Equations (12) and (15) give the ordered pairwise
conditional and joint laws, including the geometric root-length
prior and the additional insertion slot. Equations (20)–(27) give
single-origin column pruning. Equations (28)–(29) discuss ancestral
columns absent from the samples.
[Primary paper](https://doi.org/10.1371/journal.pcbi.1000172)

The endpoint law gives a geometric root length under all permitted
origin and mask parameters. Each persistent edge has a Markov deletion
mask. Successive occurrences of an insertion origin give an insertion
run. The branching model specifies the interleaving of origins.
Its independent one-edge restriction agrees with Equations (12) and
(15). The root-only independent tree restriction uses the published
deletion and substitution terms. Erasure introduces a factor at every
interval between or around visible columns, as in the scalar
deletion-only calculation for rivas2008.2.
[Hidden-column marginalization and ordered normalization](https://github.com/vltanh/phylogenetics-open-questions/pull/256)

Hwang and Green use flanking residues to affect substitution rates.
Felsenstein and Churchill couple site-rate classes with a Markov chain
along columns. The endpoint law couples insertion origins and edge
deletion masks.
[Hwang–Green](https://doi.org/10.1073/pnas.0404142101) and
[Felsenstein–Churchill](https://doi.org/10.1093/oxfordjournals.molbev.a025575)

TKF92 treats whole geometrically distributed fragments as units.
Miklós, Lunter and Holmes model long-indel histories. De Maio's
geometric indel model allows tract events, and its cumulative indel
model approximates their effects for pairwise inference. De Maio
identifies the Rivas and Eddy independence assumption when motivating
that model.
[TKF92](https://doi.org/10.1007/BF00163848),
[Miklós et al.](https://doi.org/10.1093/molbev/msh043) and
[De Maio](https://doi.org/10.1093/sysbio/syaa050)

Ezawa studies factorization across gapped segments in continuous-time
indel models. Westesson et al. compose branch transducers to reconstruct
indel histories from unaligned sequences. Weighted automata give the
matrix erasure operation.
[Ezawa](https://doi.org/10.1186/s12859-016-1105-7),
[Westesson et al.](https://doi.org/10.1371/journal.pone.0034572) and
[Mohri](https://research.google/pubs/generic-epsilon-removal-algorithm-for-weighted-automata-2/)
