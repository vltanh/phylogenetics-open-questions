# Pairwise distances can hide an alternative local genealogy

[Tria, Caglioti, Loreto and Pagnani](https://doi.org/10.1093/molbev/msq154) ask how to identify causes and effects of nonadditivity in phylogenetic data. Their paper considers repeated mutations and horizontal transfer. This draft studies expected pairwise distances and a single empirical Hamming matrix for stationary equal-input models. A two-tree mixture represents heterogeneity in the genealogy of sites; the proofs use independent sites.

- For every positive unclocked tree and chosen nearest-neighbor interchange, there is a positive mixture on the original and alternative topology with precisely the original pairwise marginals. This works for every sufficiently small positive alternative weight.
- The two possible alternative mixtures also overlap on an open set of quartet observations, including ones with nonadditive corrected distances.
- For the constructed binary examples, every marginal through three leaves agrees, while one four-leaf moment distinguishes the sources. Nevertheless, one aggregate empirical distance matrix cannot distinguish them consistently as iid site count grows with the taxon set fixed.
- With a fixed quartet internal fidelity (b), the supremum of the raw Hamming advantage of an incorrect split is ((1-1/q)b) under the uniform (q)-state model.

A separate published record gives recovery of the split union under a molecular clock. The draft does not classify the causes of observed nonadditivity under arbitrary transfer models, nonstationary substitutions or correlated site observations. [Matsen, Mossel and Steel](https://doi.org/10.1007/s11538-007-9293-y)

## Read and verify

[Paper PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Statement map](docs/theorem-map.tsv)

```sh
python checks/certify.py
python checks/package.py
```

The witness check uses only rational arithmetic. It verifies a four-leaf pair-image inversion and exact pair match, three-leaf marginal equality and a fourth-moment difference, the raw quartet reversal, and all pair entries after a six-leaf graft.

The pinned [standalone Palomar package](submission/palomar-source.zip) includes draft Lean statements. Six proofs remain unfinished. Lean and Comparator compilation were deferred. The Fourier proof and Gaussian limit are in the paper, while the Lean testing statement models the resulting positive lower bound on all aggregate-based testing errors.

## Attribution

Francesca Tria, Emanuele Caglioti, Vittorio Loreto and Andrea Pagnani posed the source question. The-Anh Vu-Le directed the research. OpenAI Codex developed the arguments, exact checks and Lean draft.
