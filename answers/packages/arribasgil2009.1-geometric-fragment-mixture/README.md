# Geometric mixtures in a fragment evolution model

The [paper](docs/paper.pdf) answers [arribasgil2009.1](../../../questions/arribasgil2009.1.json). The original TKF92 fragment history and slow-match regime stay in the model. Each fast fragment independently draws one geometric length subtype, which persists through survival and substitution. Factored forward and backward recurrences compute the exact stationary prefix likelihood and the statistics needed for generalized EM with work linear in the number of subtypes per grid cell.

A continuous beta mixture gives power-law complete gap lengths. Length-biased Gaussian quadrature gives an exact finite-state representation of the likelihood on a prescribed finite window. The finite representation itself has an exponential tail outside that window.

Run `python3 checks/verify.py`. It compares 675 compressed and dense forward calculations, 48 posterior count tables against explicit path enumeration, and 49 finite-window beta/geometric likelihoods. The stationary GEM fixture decreases negative log likelihood by about 0.20. The [results](checks/results.json) include the full curve.

The pinned Lean package has eight unfinished theorem bodies. See [the proof inventory](docs/FORMALIZATION.md). Lean and Comparator compilation are deferred.

Ana Arribas-Gil, Dirk Metzler and Jean-Louis Plouhinec posed the question and designed the original model. Thorne, Kishino and Felsenstein designed TKF92. Do et al. previously fitted extra gap states in a different pair-HMM. The-Anh Vu-Le directed this work with OpenAI Codex assistance. [Original paper](https://doi.org/10.1109/TCBB.2007.70246) [Author thesis](https://halweb.uc3m.es/esp/personal/personas/aarribas/eng/docs/these_arribas_gil.pdf) [ProbCons](https://doi.org/10.1101/gr.2821705)
