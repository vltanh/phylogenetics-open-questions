# Source and priority audit

Checked November 29, 2026. This record distinguishes catalogue questions, existing work, and this draft's claims.

| Question | Source-grounded finding | Decision |
| --- | --- | --- |
| `matsen2013-edge-pca.2` (2013) | The original paper proposed length PCA. The authors' own [guppy lpca documentation](https://matsen.github.io/pplacer/generated_rst/guppy_lpca.html) now describes that command, output files, and subdivision invariance. Its status is experimental; this does not certify every theoretical or empirical property. | Do not claim invention of length PCA. Catalogue status merits an implementation-progress correction. |
| `amphora.1` (2008) | [AMPHORA2 (Wu and Scott, 2012)](https://doi.org/10.1093/bioinformatics/bts079) incorporates Zorro probability-based alignment masking, directly relevant to the requested automation. | Check this later method before spending research effort on the old row. |
| `munch2008-barcoding.2` (2008) | [PROTAX (Somervuo et al., 2016)](https://doi.org/10.1093/bioinformatics/btw346) explicitly models missing reference sequences and unknown taxonomic groups. | Substantial later progress; do not present absent-reference correction itself as a new concept. |
| `evans2012.1` (2012) | [Original paper, Section 2](https://doi.org/10.1111/j.1467-9868.2011.01018.x) explicitly discusses root, barycentre, and diameter normalizers, then questions their cross-tree interpretation. | Develop a precise alternative interpretation with an exact computational characterization. |

The original KR source was read through its journal/PMC indexed text. Its integral/cut formula and normalization paragraph support the model used here. The transport identity is cited background, not a new or separately formalized result.

Related work includes normalized weighted UniFrac ([Lozupone et al., 2007](https://doi.org/10.1128/AEM.01996-06)) and generalized UniFrac ([Chen et al., 2012](https://doi.org/10.1093/bioinformatics/bts342)). This package does not claim to introduce normalization of phylogenetic distances in general. The new candidate is the *sharp maximum over equal-size reallocations of a fixed finite pool*, together with the exact recurrence and reductions.

Queries for pooled/conditional maxima, maximum-attainable UniFrac normalization, and fixed-mixture Wasserstein maximization did not locate this precise combination. That is a limited literature search, not a proof of novelty. A subject-matter review is required before submission as an original research result.

The reduction uses the classical NP-completeness of PARTITION from [Karp (1972)](https://doi.org/10.1007/978-1-4684-2001-2_9), problem 20. The accompanying Lean theorem proves the finite if-and-only-if and its amplification. The external complexity theorem and polynomial-size encoding argument are explicitly distinguished from the formalized arithmetic.

No catalogue statuses are changed in this PR. It contains one question directory only.
