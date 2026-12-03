# Certified fitting of quartet clade probabilities

This draft addresses [allman2011-clades.3](https://doi.org/10.1016/j.jtbi.2011.08.006) using the complete raw cladewise model for four rooted taxa. It fits both canonical shapes across 15 labelled topologies using the published clade polynomials and stochastic branch constraints. The fit is consistent for every positive finite four-taxon MSC tree. On the branch rectangle in Theorem 4, the fit correctly identifies the topology while greedy consensus fails on the same sample with probability greater than 0.988 for every sample size of at least 150,000 iid correctly observed gene trees.

This is a restricted finite-sample comparison. The rectangle lies in the known strict too-greedy zone. The prefactor and threshold are conservative upper-tail bounds, and the result assumes the standard MSC with one lineage per species. The paper states a separate bounded-bias extension to the recovery guarantee for independent noisy gene-tree calls. Typical-data performance for arbitrary branch distributions, larger trees and estimated gene trees remains open.

The published STAR result already supplies consistent clade-frequency reconstruction. The draft distinguishes its own use of the full polynomial model from STAR, the repository's sparse linear-invariant hybrid, and methods based on the distributions of restricted triples or quintets. [STAR](https://doi.org/10.1089/cmb.2012.0101) · [Sparse hybrid](https://github.com/vltanh/phylogenetics-open-questions/pull/359)

## Run

```sh
python checks/fit.py checks/example.json --tolerance 1/4000
python checks/verify.py
python checks/package.py
```

The input takes four distinct taxon names and either a list of rooted gene trees as nested binary pairs, or a list of clade frequency records. For example, a tree can be listed as `[[["A","B"],"C"],"D"]`. A frequency record has a `clade` list of two or three names and a `frequency` rational string, as in the example. An omitted frequency is taken to be zero.

The output is the fitted tree, its two survival values, and an interval containing the best attainable score. The exact-rational tolerance bounds optimization error in the clade sup norm. A probability comparison of methods requires the stated sampling assumptions. In `checks/example.json` the entries are the exact population frequencies at an interior point of the rectangle.

The [paper](docs/paper.pdf) and [TeX source](docs/paper.tex) give the validity and termination arguments. Exact checks use an independent finite coalescent enumeration to verify the tables and assess the implementation. The [theorem map](docs/theorem-map.tsv) describes seven main Lean statements. In Lean, the coding and probability targets use finite rooted topology laws with the given clade marginals. The interval-search algorithm and MSC interpretation are proved in the manuscript. Every Lean proof is unfinished, and Lean and Comparator execution were deferred.

The [standalone package](submission/palomar-source.zip) pins the toolchain and Mathlib revision. Its metadata and archive can be checked independently of Lean.

## Attribution

Elizabeth S. Allman, James H. Degnan, and John A. Rhodes posed the question and published the model table used here. The-Anh Vu-Le directed research for Formal Phylogenetics. OpenAI Codex developed the draft, exact implementation and Lean statements.
