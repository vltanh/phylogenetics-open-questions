# Geometric mixtures in a fast-fragment evolution model

Each fast fragment receives a geometric length subtype at birth. Its length and subtype persist during homologous survival. The fragment-boundary matrix is the one from Arribas-Gil, Metzler and Plouhinec. The compressed pair-HMM computes forward, backward and posterior-count recurrences with linear subtype work per cell. Generalized EM retains the stationary length bias. [Question](../../../questions/arribasgil2009.1.json) · [Manuscript](docs/paper.pdf)

Beta mixing produces power-law complete gaps. A finite Gauss mixture matches the continuous law’s stationary prefix likelihood on a prescribed window and has an exponential tail. The manuscript also gives identifiability conditions for complete-gap lengths.

Run `python -B checks/verify.py` for exact synthetic likelihood and posterior-count checks, boundary cases, the finite-window example and a monotone GEM fit. [Verification and Lean scope](docs/FORMALIZATION.md) · [Source archive](submission/palomar-submission.tar.gz)
