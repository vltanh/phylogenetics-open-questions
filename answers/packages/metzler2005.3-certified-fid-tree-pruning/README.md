# Certified tree pruning for critical fragment-indel likelihoods

[Metzler, Fleißner, Wakolbinger and von Haeseler, §3.6, p. 264](https://doi.org/10.1007/3-540-27110-4_11) ask how to compute the multiple-word FID forward equation beyond a few input sequences. The draft rewrites the raw flank-marked likelihood as a tree sum over internal words. It retains finite candidate-word sets and propagates two-sided likelihood bounds through the tree.

The key calculation is an exact branch row total. Summing over child words in [Metzler’s Table 1](https://doi.org/10.1093/bioinformatics/btg026) gives `a + (1−a)ρ^(n+1)` for a parent of length `n`, fragment survival `a` and extension `ρ`. This gives the omitted mass without enumerating omitted words. The likelihood brackets converge under nested enlargement and include silent histories. The algorithm’s work is linear in the number of tree edges at fixed retained word lengths and set sizes. Edit-ball dictionaries yield polynomial time in word length at a fixed radius. The proof and checker include a separate geometric tilt for choosing radii, and the draft gives an explicit short-branch certificate on 128 leaves with identical observed words.

The draft also proves raw marked branch symmetry with the stationary letter weights. This lets the tree be rooted at an observed tip while retaining the model’s unnormalized flank factors. The length denominator uses the same pair tables with letters summed out. The draft identifies the relation to [branch-transducer composition](https://doi.org/10.1093/bioinformatics/btg1019), [ProtPal profile restriction](https://doi.org/10.1371/journal.pone.0034572), and [joint subcritical TKF2 search](https://doi.org/10.1080/10635150590950371). The fixed-quartet result in [PR 1408](https://github.com/vltanh/phylogenetics-open-questions/pull/1408) restricts observed prefixes. This method restricts internal words and avoids maintaining a common all-leaf prefix vector.

The reference code implements the finite pair and tree recursions, and compares them with exhaustive small cases. The proof gives a numerical scheme with certified error. General bounds on the number of words needed and empirical performance on large datasets remain open.

- [TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Reference checker](checks/verify.py), run using `python checks/verify.py`
- [Manuscript-to-Lean map](docs/theorem-map.tsv)
- [Standalone Palomar archive](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256), verified using `python checks/package.py`

Seven Lean proofs remain unfinished. The tree factorization, tree-level interval convergence and construction of the tilted transfer appear in the manuscript. Lean and Comparator execution were deferred.

The package pins Lean `v4.37.0-rc1` and Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The Palomar v0.4 schema is pinned to revision `99c678e569c7c4c0772db297c5ddd5e4c9b6322e`, SHA-256 `25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce`.

Dirk Metzler, Roland Fleißner, Anton Wakolbinger and Arndt von Haeseler posed the question and developed the fragment model. The-Anh Vu-Le directed the research for Formal Phylogenetics. OpenAI Codex developed the proofs, wrote the reference checks and prepared the Lean statements.
