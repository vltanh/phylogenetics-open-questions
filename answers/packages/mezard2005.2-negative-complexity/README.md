# A binary counterexample to the negative-complexity reconstruction criterion

Mézard and Montanari's Conjecture 1 is false with its stated marginal consistency hypothesis. On the 4-ary tree, take the reversible binary symmetric channel with flip probability \(101/400\) and eigenvalue \(99/200\). Take a trial law with magnetizations \(9/10\) and \(-9/100\) and respective masses \(1/11\) and \(10/11\). Its posterior barycentre is uniform and both posteriors are interior. The complexity is strictly between \(-8\times10^{-6}\) and \(-7\times10^{-6}\). The channel is strictly subcritical, with \(4(99/200)^2=9801/10000\), so the root information tends to zero.

The same skew-moment mechanism gives counterexamples for every branching factor at least two. For binary trial laws invariant under exchanging the colors, the negative-complexity implication holds by the frustrated-kernel result and the alternating-level spin flip.

## Source and prior work

- Consistency is the barycentre condition immediately after equation (18). The color-permutation condition is equation (15), and the vertex and edge signs are given in equations (20)–(22). Conjecture 1 asks the implication under consistency in Section 3.2. Proposition 3 proves it for frustrated kernels. The trial family in Section 3.3 has the stronger color symmetry. [Mézard and Montanari](https://doi.org/10.1007/s10955-006-9162-3)
- Theorem 1.1(ii) gives binary nonreconstruction under the strict subcritical inequality. The manuscript also proves this implication here by entropy contraction. [Evans, Kenyon, Peres and Schulman](https://doi.org/10.1214/aoap/1019487349)
- The nearby catalogue records address particular Potts thresholds, tree-to-graph reconstruction, and clustering. The ferromagnetic Potts graph result of Dembo, Montanari, Sly and Sun concerns a limiting log-partition function evaluated at a suitable belief-propagation fixed point. It provides no implication about arbitrary marginally consistent trial laws in the present functional. [Dembo, Montanari, Sly and Sun](https://arxiv.org/abs/1207.5500)
- Exact-ID and semantic searches of the repository, all-state PR listings, the original arXiv and journal formulations, and the primary reconstruction literature found no earlier counterexample to this formulation.

## Files and checks

- [Draft paper in TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Exact checker](checks/verify.py) verifies the original normalized weights, consistency, strict subcriticality and the rational sign certificate. Run `python3 checks/verify.py`. It uses only the Python standard library.
- [Draft Lean definitions](lean/NegativeComplexity/Defs.lean) and [nine theorem statements](lean/NegativeComplexity/Main.lean) include the actual finite boundary law, the sign certificate, a quantitative information decay statement, the counterexample and the extensions. The Taylor statement takes finite trial laws, which include all witnesses. The proof bodies remain unfinished.
- [Standalone Palomar archive](submission/palomar-submission.tar.gz) and [SHA-256 checksum](submission/SHA256SUMS). The Lean project pins Lean v4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Lean elaboration, kernel verification and Comparator are deferred.

Marc Mézard and Andrea Montanari posed the conjecture and defined the complexity. The-Anh Vu-Le directed the investigation. OpenAI Codex developed the counterexample, sign certificate, extensions and draft deliverables.
