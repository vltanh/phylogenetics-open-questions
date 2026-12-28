# What replicate split frequencies measure in MetaPIGA

Catalogue question [metapiga2.2](../../../questions/metapiga2.2.json) asks whether branch frequencies from repeated metaGA searches estimate posterior probabilities. The draft analyzes the published stopping rule, gives a time-uniform audit, and characterizes split frequencies on five taxa. [Original paper](https://doi.org/10.1186/1471-2105-11-379)

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Calibration and flow code](checks/calibrate.py) and [exact benchmark](checks/verify.py). Run `python checks/verify.py` from this directory. No external Python dependency is needed.
- [Draft Lean](lean/MetaGASupport/Main.lean) and [standalone Palomar source](submission/palomar-submission.tar.gz) with [checksum](submission/SHA256SUMS). Eight Lean proofs remain unfinished. Lean and Comparator are deferred.

The benchmark uses the earlier exact quartet search law. It does not evaluate the released program on empirical alignments. [Related draft](https://github.com/vltanh/phylogenetics-open-questions/pull/157)

Raphaël Helaers and Michel C. Milinkovitch posed the question. OpenAI Codex derived and drafted the new results under research direction from The-Anh Vu-Le.
