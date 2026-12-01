# Rooted supertrees with hard fans and conflicting triples

**gent2003.1 — Literature.** Moore and Prosser's 2008 constraint program accepts unresolved input fans (equation 4, p. 920), can suppress incompatible observations, and specifies a full backtracking objective for maximum retained support (Section 6.4, p. 933). A hard three-way polytomy requires three equal similarities. A soft unresolved triple permits every resolution. [Source question, Section 3, p. 841](https://doi.org/10.1007/978-3-540-45193-8_63) · [Published answer](https://doi.org/10.1613/jair.2580)

The [paper](docs/paper.pdf) also gives a topology-counting form of the model. Each matrix entry equals the number of strictly smaller entries in its own row. The constraint selects one numerical matrix per rooted topology, so a score-fibre count counts trees. This construction uses Roy and Pokutta's lowest-common-ancestor cluster cardinalities and their tree–ultrametric correspondence. The row formula and its application to counting are a literature-derived synthesis. [TeX](docs/paper.tex) · [Roy and Pokutta, Corollary 8](https://jmlr.org/papers/v18/17-081.html)

## Source bridge and verification

- **normalize** reconstructs a hierarchy from its threshold balls, identifies the row-rank matrix, and checks resolved-triple and hard-fan semantics.
- **inverse** states that encoding a hierarchy gives a normalized matrix from which the same hierarchy is recovered.
- **score_fibre** gives an actual bijection on each total-weight fibre. Positive violations may be counted as suppression costs, and full reification fixes even a zero-weight switch.

The Lean definitions use all descendant clades of a rooted tree, including the singleton and full clades. The matrix diagonal is set to the maximum possible value for ball reconstruction. Triple and fan tests use distinct leaves. All three library proofs are explicitly unfinished, mirrored by three Challenge placeholders. Lean compilation, the axiom audit, Comparator and Palomar preflight are deferred. The [standalone archive](submission.zip) places Lake and the pinned dependencies at its root.

Run `python3 checks/verify.py`. Direct set-partition generation checked every hierarchy on 2 through 6 leaves (1, 4, 26, 236 and 2,752 topologies). A separate exhaustive scan of all admissible matrices up to four leaves checked that each normalized matrix is a tree code and preserves every local outcome. The checker also verifies the two optimal trees in the conflicting triplet/fan example. Tectonic generated the two-page PDF. The static source and metadata inspections check file structure and target correspondence.

Gent, Prosser, Smith and Wei posed the question. Moore and Prosser contributed the published CP construction and conflicting-input methods. Roy and Pokutta proved the cardinality-ultrametric correspondence. OpenAI Codex prepared the source comparison, the row-rank argument, Python checks and draft Lean declarations. The Formal Phylogenetics catalogue supplied the question. Independent mathematical review is pending. Catalogue and PR searches found no earlier dedicated record for gent2003.1; gent2003.2 concerns solver efficiency.
