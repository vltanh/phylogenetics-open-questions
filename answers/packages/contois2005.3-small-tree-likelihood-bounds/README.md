# Small-tree likelihood bounds and an exact CFN tripod fit

[Question contois2005.3](../../../questions/contois2005.3.json) · [PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone Palomar source](submission/palomar-source.zip)

For symmetric binary, Jukes–Cantor, and Kimura 2- and 3-parameter models on a fixed unclocked tree with independent edge parameters, the draft bounds the number of strict local maxima by `(1+D k^(n-1))^d`. Here `k` is the state count, `n` the number of leaves, `d` the number of independent rate coordinates, and `D` the degree bound for a pattern probability. The bound is independent of the alignment length and includes zero-rate faces. It also applies to isolated global maxima.

On the CFN tripod the sharp bound on finite local maxima is one. For every data vector, the fitted law is unique in the closed cube and the package gives its exact formula. Tied correlations and missing patterns are allowed. The middle empirical pair correlation decides whether the fit uses only finite lengths. Every finite local maximum is the global fit.

Contois and Levy ask for bounds for the other small-tree models in the catalogue in Chapter 15. The unclocked model classes above match its companion definitions for a uniform root and independent edge parameters. The catalogue also includes rooted clock models. The new count bound leaves those and non-strict continua outside its scope. [Original question](https://doi.org/10.1017/CBO9780511610684.022) · [Chapter 15](https://doi.org/10.1017/CBO9780511610684.019) · [Companion conventions](https://www.coloradocollege.edu/aapps/ldg/small-trees/small-trees_1.html)

Hoşten, Khetan and Sturmfels give generic complex ML degrees. Kosta and Kubjas compute constrained critical points via semialgebraic boundary pieces. Hill, Roch and Rodriguez classify the CFN tripod fit assuming all classes are observed and all three empirical pair moments are distinct and nonzero. The new formula drops those data assumptions and the proof classifies finite local maxima via a log-linear convexity argument. [HKS, Examples 14–17](https://arxiv.org/abs/math/0408270) · [Kosta and Kubjas, Sections 3–4](https://doi.org/10.1007/s11538-018-0523-2) · [Hill, Roch and Rodriguez, Theorem 2.4](https://doi.org/10.1007/s11538-024-01340-x)

Run `python checks/tripod.py 4 1 1 1` for exact pair moments and squared fidelities, with counts ordered +++, ++−, +−+, +−−. Run `python checks/verify.py` to replay 1,000 exact fits and 125,000 comparisons. Python uses only the standard library.

The draft Lean statements cover the open-face and full-cube bounds and the global and finite-local tripod claims. Four proof bodies are unfinished. Lean elaboration and Comparator are deferred. The standalone project pins Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

The-Anh Vu-Le directed the investigation. OpenAI Codex developed the proof, exact fit, checks, TeX and draft Lean. The paper credits the original question, model catalogue and earlier theorems to their authors.
