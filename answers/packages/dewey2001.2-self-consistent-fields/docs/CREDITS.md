# Credits and correspondence

T. Gregory Dewey posed the question and proposed the arithmetic profile field. Dan Gusfield supplied the center-star construction for metric optimization. Chuong B. Do and colleagues and Usman Roshan and Dennis R. Livesay contributed posterior consistency alignment. Akira R. Kinjo developed the self-consistent alignment lattice gas. Martin J. Wainwright and Michael I. Jordan give the variational product-coordinate update. [Dewey](https://doi.org/10.1089/106652701300312931) · [Gusfield](https://doi.org/10.1007/BF02460299) · [ProbCons](https://doi.org/10.1101/gr.2821705) · [Probalign](https://doi.org/10.1093/bioinformatics/btl472) · [Kinjo](https://pmc.ncbi.nlm.nih.gov/articles/PMC5042171/) · [Variational methods](https://doi.org/10.1561/2200000001)

The-Anh Vu-Le directed the research. OpenAI Codex developed the finite row-path fields, convergence and partition arguments, exact checks and Lean draft. The pairwise local SDP question has a distinct normalization and traceback objective. [PR #1038](https://github.com/vltanh/phylogenetics-open-questions/pull/1038)

The Lean draft uses the actual finite column paths, projected maximal runs and dependent row path types. Indexed residues at center slots carry the match weights. The grid implementation, quantitative sweep convergence and Hoeffding application are explained in the paper.

| Manuscript result | Draft Lean target |
| --- | --- |
| Section 1, lift and recover every center pair path | `canonicalLift` |
| Theorem 1, row-coordinate improvement | `coordinateGain` |
| Theorem 1, total variation step bound | `logFieldLipschitz` |
| Theorem 1, unique weak-interaction field | `logFixedPoint` |
| Theorem 2, arithmetic total variation step bound | `arithmeticFieldLipschitz` |
| Theorem 2, unique weak-interaction arithmetic field | `arithmeticFixedPoint` |
| Theorem 3, full partition enclosure | `partitionEnclosure` |

All seven proofs are unfinished. Lean and Comparator compilation were deferred.
