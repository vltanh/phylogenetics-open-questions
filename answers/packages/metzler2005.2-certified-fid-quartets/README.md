# Certified quartet scoring for fragment insertion and deletion

[Metzler, Fleißner, Wakolbinger and von Haeseler, §4, pp. 265–266](https://doi.org/10.1007/3-540-27110-4_11) ask for a quartet-puzzling guide built from statistically fitted unaligned words. The draft gives a direct scoring algorithm for the flank-marked edge-specific FID scan in §3.6 and shows how to propagate certified score bounds through the puzzling votes.

The algorithm factors out silent runs once per input transition table. It gives a lower likelihood on any retained prefix set and an upper error bound from first exits. The same construction brackets the probability of the observed words conditional on their lengths. A strict gap certifies the best topology among the three same-convention profiles and can certify an insertion before all votes are known. The manuscript covers fixed parameters, finite grids and certified refinement on positive compact parameter boxes. The reference checker takes rational marked chains as input. It does not construct the publication’s full tree-event transition table.

The draft also treats the finite ancestral-word branch defined in [Metzler 2003, §2](https://doi.org/10.1093/bioinformatics/btg026). For positive fragment extension and two positive branch times, redrawing fragmentation between those branches strictly increases expected descendant length for every initial length compared with one branch of their combined time. This concerns the finite branch law before right-flank conditioning. It gives a reason to distinguish a freshly fitted quartet model from the corresponding exact marginal in that branch model.

[Hein, Jensen and Pedersen, eqs. (18), (22)](https://doi.org/10.1073/pnas.2036252100) treat exact TKF91 scoring and silent-state linear equations. [Lunter et al., §5 and Fig. 3](https://doi.org/10.1089/106652703322756122) fit the three unaligned TKF91 quartet topologies. The published FID forward equations are already recorded for [hein2003.3](../../literature--hein2003.3-published-fragment-likelihood.json). [Strimmer and von Haeseler, pp. 965–966](https://doi.org/10.1093/oxfordjournals.molbev.a025664) give the insertion votes and consensus when quartet scores are already available.

Repository precursors include a first-exit certificate for a [Gibbs leaf update](https://github.com/vltanh/phylogenetics-open-questions/pull/973), a signed recursion for [inherited fragments](https://github.com/vltanh/phylogenetics-open-questions/pull/1077), [substitution quartet joining](https://github.com/vltanh/phylogenetics-open-questions/pull/1396), and [local TKF2 quartet proposals and annealing](https://github.com/vltanh/phylogenetics-open-questions/pull/1402). The FID results here concern raw four-word marginal profiles and the original puzzling vote. Full-pipeline timings, progressively estimated internal sequences and annealing performance remain outside the analysis.

- [TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact finite checker](checks/verify.py), run using `python checks/verify.py`
- [Manuscript-to-Lean map](docs/theorem-map.tsv)
- [Standalone Palomar archive](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256), verified using `python checks/package.py`

Seven Lean proof bodies remain unfinished. The drafted statements cover the marker, silent closure, exit and ratio estimates, profile and insertion inequalities and the algebraic branch defect. The rooting convention, derivation of the FID transition bounds, and full optimization argument are in the paper. Lean and Comparator execution were deferred.

The package pins Lean `v4.37.0-rc1` and Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The Palomar v0.4 schema is pinned to revision `99c678e569c7c4c0772db297c5ddd5e4c9b6322e`, SHA-256 `25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce`.

Dirk Metzler, Roland Fleißner, Anton Wakolbinger and Arndt von Haeseler posed the question and developed the fragment model. The-Anh Vu-Le directed the research for Formal Phylogenetics. OpenAI Codex developed the proofs, wrote the reference checks and prepared the Lean statements.
