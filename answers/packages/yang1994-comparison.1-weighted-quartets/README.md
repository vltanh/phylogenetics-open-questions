# Likelihood weights for recoded quartet characters

[`yang1994-comparison.1`](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions/yang1994-comparison.1.json) asks whether each site's likelihood contribution and variability can inform parsimony weights. Yang, Goldman and Friday’s Table 4 already shows a likelihood contrast for three-state patterns such as ACAT. [Original article, pp. 322–323](https://doi.org/10.1093/oxfordjournals.molbev.a040112)

For equal-input quartets with equal pendant retentions in each mixture class, collapse the two singleton states of a `2+1+1` pattern into one binary state. Weight this character and the original `2+2` characters by their log likelihood ratios for the split joining the repeated pair. The resulting Fitch score recovers every fixed-parameter likelihood ranking, including ties. Scalar weights on the original `2+1+1` character leave its Fitch score tied. For a uniform state distribution, the `2+2` weight always exceeds the `2+1+1` weight, and their ratio varies with the rate. The class and split counts support repeated exact likelihood evaluation after one pass through the alignment. Unequal pendant lengths and larger trees are outside the current result.

- [Draft PDF](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Exact checker](checks/verify.py) and [recorded outputs](checks/results.json). Run `python checks/verify.py` from the package. The checker compares all quartet patterns for alphabets of size two through five under four mixture designs, and checks the recoding against independent enumeration of both ancestral states.
- [Lean definitions](lean/WeightedQuartets/Defs.lean) and [twelve draft statements](lean/WeightedQuartets/Main.lean). Twelve proof bodies are explicitly unfinished. Lean and Comparator compilation were deferred.
- [Standalone Palomar source](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256). The source pins Lean v4.37.0-rc1 and Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

The-Anh Vu-Le directed the research. OpenAI Codex developed the weighted recoding and proofs, performed the checks, and prepared the manuscript and Lean statements. The draft credits the original authors and the published equal-input and parsimony results.
