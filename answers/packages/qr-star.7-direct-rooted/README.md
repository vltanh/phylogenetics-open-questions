# Direct reconstruction of a rooted species tree from unrooted gene trees

The package proposes a resolution of `qr-star.7`, closely related to `quintet-rooting.10`. With at least five taxa, independent complete true unrooted gene trees, one lineage per taxon, and a rooted binary MSC species tree with positive finite internal branch lengths, the estimator recovers the rooted species topology consistently. It takes gene topologies alone as input.

Each query pads a triple with two taxa, decodes its rooted quintet, and returns the rooted triple. Centroid edge search uses at most $(n-2)\lceil\log_2(2n-3)\rceil$ such queries. All queries use the same loci. The proof gives the error bound $30Q_T\exp(-2m\tau^2/25)$ whenever the margin $\tau$ is at most the smallest required strict gap along the exact-answer path. The default margin tends to zero and yields pointwise consistency.

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Reference estimator](checks/direct_rooted.py) and [finite checks](checks/verify.py)
- [Draft Lean statements](lean/DirectRooted/Main.lean), [definitions](lean/DirectRooted/Defs.lean), and [Palomar source archive](submission.zip)

From the repository root, run `python3 answers/packages/qr-star.7-direct-rooted/checks/verify.py`. The check covers all 11,463 rooted topologies on three through seven taxa with an exact oracle, all 10,920 ordered conflicting quintet-signature pairs, one exact rational coalescent law for each of the 105 rooted quintets, and three end-to-end Newick cases. A separate four-point-distance review independently checked 146,598 insertion positions through eight actual taxa.

Run `python3 answers/packages/qr-star.7-direct-rooted/checks/direct_rooted.py genes.nwk` to estimate a topology from an unrooted Newick forest. The estimator uses the SHA-256-pinned parser, restriction evaluator, and signature table from sibling package [`qr-star.6-margin-rooting`](../qr-star.6-margin-rooting). The standalone archive contains the Lean and paper sources and does not require the sibling directory. Its Lean project pins the toolchain and Mathlib transitive dependencies in `lean-toolchain` and `lake-manifest.json`.

The Lean draft gives the score and gap model, centroid side bound and total query budget, adaptive program and trace, product locus measure, risk, and consistency. It represents the tree-to-program geometry and coalescent signature instantiation as hypotheses established in the paper. The explicit finite certificate is available in `qr-star.6`; its validation is repeated by the Python check here. The five Solution/Main proof holes are `local_stability`, `candidate_shrink`, `total_query_bound`, `direct_risk`, and `direct_consistency`. The `truth_path_agreement` proof is written in source. Lean compilation and Comparator execution were deferred.

Yasamin Tabatabaee, Sebastien Roch, and Tandy Warnow posed the question. The-Anh Vu-Le directed the investigation. OpenAI Codex drafted the argument, software, manuscript, and Lean formalization. Rooted ordinal insertion and the quintet signature table are prior work. See the manuscript and [research log](RESEARCH.md) for source and provenance details.
