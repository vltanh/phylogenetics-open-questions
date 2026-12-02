# Credits and correspondence

István Miklós and Zoltán Toroczkai formulated the question and the geometric batch insertion model. István Miklós, Gerton Lunter and Ian Holmes developed the long-indel model and chop-zone likelihood. Kiyoshi Ezawa established more general factorization criteria and local probability equations. Brian Munsky and Mustafa Khammash developed finite state projection. [Source paper](https://doi.org/10.1007/3-540-44696-6_1) · [Long-indel model](https://doi.org/10.1093/molbev/msh043) · [Factorization](https://doi.org/10.1186/s12859-016-1105-7) · [Local equations](https://doi.org/10.1186/s12859-016-1167-6) · [Finite state projection](https://doi.org/10.1063/1.2145882)

The-Anh Vu-Le directed the catalogue work. OpenAI Codex developed the present clipped-suffix gap model, uniform exponential length certificate, exact arithmetic checks and Lean draft. The proof relies on the particular terminal convention. Related catalogue work records the published reversible block-indel model and treats a distinct reversible model with context-dependent rates and inversions by finite projection. [Catalogue PR #980](https://github.com/vltanh/phylogenetics-open-questions/pull/980) · [Catalogue PR #787](https://github.com/vltanh/phylogenetics-open-questions/pull/787)

The Lean files encode the whole marked-word process and two binary gap processes by finite killed generators. The full branch transition law is the increasing limit of global length projections. Letter factors use the stationary insertion distribution and substitution matrix exponential. All six target proofs are unfinished.

| Manuscript result | Draft Lean target |
| --- | --- |
| Equation (5) and Poisson tail | `uniformizationTail` |
| Theorem 1, homology factorization before letter emissions | `factorHomology` |
| Theorem 2, mass crossing the word-length cutoff | `globalCutoff` |
| Theorem 2, normalization at finite times | `nonexplosion` |
| Theorem 2, uniform error for each homology | `homologyCutoff` |
| Theorem 2, common error for the raw observed word | `rawCutoff` |

Equation (1), the stopping-time construction and the path-DAG complexity are justified in the manuscript. The Lean claims use the finite-matrix formulation and do not formalize those derivations. Lean and Comparator compilation were deferred.
