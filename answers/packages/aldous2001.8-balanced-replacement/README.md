# Neutral and selective replacement at fixed species richness

Every event replaces one living species by a daughter of another, so total richness stays fixed at every step. One inherited mark starts in a single species. The marked cladogram has the Kingman/Yule topology conditional on the within- and between-type event schedule, even under an advantage for the marked type.

If relative marked fitness is assumed constant, a complete record of marked richness supplies an exact conditional test using the number of losses before fixation. Allowing frequency-dependent fitness creates an identification limit. A strictly favored mark can have the same complete successful history as neutrality, including event times and replacement identities. Unconditional fixation rates can distinguish the exhibited models.

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Original formulation, literature and scope](docs/sources.md)
- [Exact reference calculation and checks](checks/verify.py) and [results](checks/results.json)
- [Pinned Lean source](lean/BalancedReplacement/Core.lean) and [standalone Palomar archive](palomar-source.zip)

Run `python3 checks/verify.py 10 0` for the neutral conditional probability of a monotone fixing path at richness ten. Use `--fitness 3/2` to evaluate a constant-fitness alternative or `--verify` to replay all finite checks. The verifier uses integer path counts and exact fractions. Fossil snapshots alone do not supply the required complete marked-count path.

The Lean draft states fifteen results from the paper. The draft represents scheduled shape probabilities by finite identity enumeration and the timed laws by products of event densities. The manuscript justifies their stochastic interpretation and gives the marked-tip subsampling extension and the layered algorithm. All fifteen Lean proofs remain unfinished. Lean and Comparator compilation were deferred.

David J. Aldous posed the question and formulated the exchangeable shape argument. The cited primary authors provide the neutral turnover models, conditioned ruin probabilities and harmonic-transform method. OpenAI Codex developed the draft and checks under The-Anh Vu-Le's direction. A separate Codex review checked the mathematical argument.
