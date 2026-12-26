# Sharp Hamming safety radii under equal-input saturation

[Tria, Caglioti, Loreto and Pagnani](https://doi.org/10.1093/molbev/msq154) ask for precise limits of distance-based phylogeny. This draft treats perturbations of raw Hamming distances from a uniform equal-input tree with leaf-path diameter at most (D) and internal lengths at least (ell). Lengths are in negative-log-fidelity units.

The optimal universal raw-Hamming radius is ((1-1/q)e^{-D}(e^ell-1)/2). A quartet interval decoder attains this bound. The exact radius of clipped log-four-point is strictly smaller, with the two regimes in Theorem 2. A rational quartet example inside the optimal radius defeats corrected SBiX for every exponent, neighbor joining and balanced minimum evolution. It requires no clipping and its observed Hamming values can occur in a binary alignment. The larger-tree SBiX search behavior and arbitrary substitution models remain open.

The binary quartet sample lower bound applies even with full site patterns and matches the diameter and internal-length dependence of the Hamming decoder in the high-saturation regime. The accompanying literature record distinguishes the already published safety radii in additive distance units and the obstruction when the equal-input observation map depends on an unknown Gamma shape.

## Reproduce

```sh
python checks/reconstruct.py checks/example.json
python checks/verify.py
python checks/package.py
```

The example is the strict corrected-method counterexample from the paper. The interval decoder returns its true split. The input accepts a square symmetric raw Hamming matrix, taxon names, alphabet size, minimum fidelity (e^{-D}), maximum internal fidelity (e^{-ell}) and an error tolerance in raw Hamming units. Entries and bounds can be rational strings. It reports either a topology, an ambiguous or infeasible quartet, or an incompatible quartet system. The topology certificate assumes that some model tree obeys the stated class and error bounds. The implementation certifies each quartet using exact rational operations and verifies compatibility before reporting a tree.

[TeX](docs/paper.tex) · [PDF](docs/paper.pdf) · [Theorem map](docs/theorem-map.tsv) · [Standalone Palomar source](submission/palomar-source.zip)

Five draft Lean proofs remain unfinished. Lean and Comparator execution were deferred. The theorem map specifies the scope of the Lean statements and the interval-algorithm details that remain in the manuscript.

## Attribution

The question is due to Francesca Tria, Emanuele Caglioti, Vittorio Loreto and Andrea Pagnani. The-Anh Vu-Le directed the research. OpenAI Codex developed the draft arguments, exact decoder and Lean statements.
