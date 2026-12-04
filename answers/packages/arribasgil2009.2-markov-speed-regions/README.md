# Several evolutionary speeds in a regional fragment model

The [paper](docs/paper.pdf) answers [arribasgil2009.2](../../../questions/arribasgil2009.2.json). A Markov chain of regions gives each region its own substitutions, lengths and TKF92 birth and death rates. The construction keeps the original matched anchor and regional fragment process. It gives a closed stationary occupation formula and exact pair-alignment likelihood with work linear in the number of classes and allowed class switches per grid cell.

For an aligned anchor-only redraw submodel, consecutive match probabilities establish a lower bound on the number of distinct observable regimes and identify their rates and frequencies when the redraw probability is supplied. The rank bound persists near the positive-indel boundary. The parameter recovery statement is for aligned columns.

Run `python3 checks/verify.py` for exact comparisons on 900 pair-grid likelihoods, 12 speed recovery checks, and four positive-indel Hankel minors. The [Lean proof inventory](docs/FORMALIZATION.md) lists seven unfinished targets. The standalone Palomar project pins the toolchain and dependencies. Lean and Comparator compilation are deferred.

Ana Arribas-Gil, Dirk Metzler and Jean-Louis Plouhinec posed the question and developed the original slow/fast model. Löytynoja and Goldman used multiple affine-gap classes in PRANK. The-Anh Vu-Le directed this work with OpenAI Codex assistance. [Original question](https://doi.org/10.1109/TCBB.2007.70246) [PRANK regional model](https://doi.org/10.1098/rstb.2008.0170)
