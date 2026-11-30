# Question selection and priority audit

**Result status: Claimed.**

## Catalog entry

- ID: lafond2016.2
- Hub: species-tree
- Family: Duplication, loss, transfer and paralogy
- Kind: theoretical
- Original paper: Lafond, Chauve, El-Mabrouk and Ouangraoua, *Gene Tree Construction and Correction Using SuperTree and Reconciliation*, arXiv:1610.05068 (2016); final IEEE/ACM TCBB 15(5) (2018), 1560–1570.
- Location: conclusion, page 11 of the preprint.
- [Original preprint](https://arxiv.org/abs/1610.05068)
- [Final DOI](https://doi.org/10.1109/TCBB.2017.2720581)

The question asks whether reconciliation-cost supergene trees have the inapproximability properties already known for duplication cost.

## Why this question

The problem has been open in the catalog for about a decade. A nearly linear approximation barrier would resolve the original authors' intended comparison and cover a broad input class. The useful route is a quantitative extension of the original coloring construction, rather than another proof of plain decision hardness.

The continuation audit inspected repository question folders and 200 recent and older PR records. No earlier attempt for lafond2016.2 was found. The currently active conversion and FastMulRFS projects were strengthened in their existing PRs; this new question receives its own directory and PR.

## Prior work and bounded literature check

1. [Lafond–Ouangraoua–El-Mabrouk 2015](https://doi.org/10.1186/1471-2105-16-S14-S4), Theorem 1, proves near-linear inapproximability for duplication and pre-speciation duplication. Its graph constraints are reused with attribution.
2. The 2016/2018 conclusion explicitly leaves the reconciliation-cost comparison open.
3. [Delabre et al. 2020](https://doi.org/10.1186/s13015-020-00171-4) proves segmental super-reconciliation hardness. Its supplementary construction and later citations make a claim of newly discovered plain duplication–loss NP-hardness unsuitable. The present result targets the stronger approximation question.
4. [FullSynesth](https://doi.org/10.1007/s00224-025-10259-2) refers to classical reconciliation-cost hardness, without supplying the gene-count approximation barrier proved here.
5. Exact-title, supergene-tree reconciliation approximation, and later-work searches found no primary source establishing the present N^(1−ε) result. This is a bounded priority check, not a certification that no such work exists.

## Established and remaining

Established: ordinary unit DL cost, a bijective gene–species map, full sampling, all candidate supertrees, nearly linear gene-count inapproximability, and the triplet-only consequence.

Not settled: approximation guarantees in total input bit length with the same exponent, restricted graph/forest classes, parameterized algorithms from the neighboring catalog questions, or other event weights. The proof does not claim a practical approximation algorithm.

The finite tree and cost reduction is supplied in Lean source. The classical hardness theorem, standard determination of binary trees by rooted triples, and computational/asymptotic accounting are explicit paper-level dependencies.
