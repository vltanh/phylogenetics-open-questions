# Quadratic-size character subfamilies for perfect phylogeny

The [draft manuscript](docs/paper.pdf) advances [warnow1993.1](../../../questions/warnow1993.1.json). A deterministic reduction retains at most \(1+\binom{n-2}{2}\) original columns and preserves the set of binary perfect phylogenies. A compatible input needs at most \(\binom{n-2}{2}\) columns. Composing the reduction with Kannan and Warnow’s published decision procedure gives \(O(n^2k+n^6+4^r n^5)\) time, which meets the conjectured form when \(k\ge n^4\).

The proof replaces every character with representative-pair quartet constraints, then uses a sparse row basis over \(\mathbb F_2\). The paper gives the exact relationship to earlier sparse quartet equations, the repository’s dowden2010.3 draft and the 1997 decision algorithm. Published results cover \(k\le n\) and \(r\le4\). The arbitrary-state-cap window \(n<k<n^4\) remains open under these bounds. The published eight-state obstruction concerns a separate constant-size local-test conjecture.

The finite comparisons in [checks/verify.py](checks/verify.py) enumerate all unrooted binary trees on four through six labelled leaves and check the quartet criterion, edge-vector rank, and retained character families against direct state-hull convexity. The family checks cover all pairs of characters, every tree's full compatible family, and deterministic samples of longer families.

## Lean and Palomar source

The [Lean project](lean) stands alone with a pinned Lean version, Mathlib commit, manifest, license and [Palomar files](lean/palomar/CharacterCompression). Its definitions implement the paper's finite trees, characters, quartet equations and stage costs. Its main module states both parts of Lemmas 1 and 2, the exact subfamily theorem, and the arithmetic bounds for Theorem 4. The Lean stage-count model includes the published solver's cost as a summand. The manuscript gives the algorithm, its correctness and the unit-cost accounting.

All seven main proofs are unfinished. The solution wrappers delegate to these proof drafts. Lean compilation, kernel verification and Palomar preflight are deferred. The manuscript and finite checks provide the current evidence.

## Credit

Sampath Kannan and Tandy Warnow posed the conjecture. The-Anh Vu-Le directed this research and the package. OpenAI Codex developed the proof, manuscript, finite checks and draft formalization. Earlier mathematical results are attributed at their uses in the manuscript.
