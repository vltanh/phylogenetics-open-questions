# The limiting beta-splitting leaf-height process

**Literature · aldous1996.6.** Haas, Miermont, Pitman and Winkel answered the process question in 2008. For −2 < β < −1, the randomly ordered leaf-depth curve rescaled by n^(β+1) converges in probability in the uniform norm, under the strongly sampling-consistent coupling, to the continuous height function of the self-similar fragmentation tree. Corollary 16 is the specialization to Aldous’s model. Section 4.3 explicitly credits his earlier conjecture. [Original question, §6.1](https://www.stat.berkeley.edu/~aldous/Papers/me69.pdf) · [Published answer, Theorem 15 and Corollary 16](https://doi.org/10.1214/07-AOP377) · [Full text](https://arxiv.org/pdf/math/0604350)

The 1996 question places leaf i at i/n. The published result places it at i/(n+1), between two zero endpoints. The deterministic change of time t ↦ nt/(n+1) exactly identifies the interpolated leaf values and shifts time by at most 1/(n+1). The draft also treats a unit root-edge difference and continuous observables. [Draft paper](docs/paper.pdf) · [Source](docs/paper.tex)

## Formalization and checks

**Lean status:** AI reviewed and Lean verified. The eight Comparator targets cover the manuscript’s three transfer propositions, using the published fragmentation limit as an explicit hypothesis. All eight passed in Lean, NanoDa, and verified con-ron. The enforcing audit checked 50 declarations. The rational oracle checked 6,927 knot, interpolation and displacement cases. [Proof draft](lean/BetaHeight/Transfer.lean) · [Alignment and metadata](lean/palomar/BetaHeight/formalization.yaml)

The standalone package has a root Apache 2.0 license, project path `lean`, configuration `lean/palomar/BetaHeight/comparator.json`, and metadata `lean/palomar/BetaHeight/formalization.yaml`. To reproduce the formal checks, run `lake build`, `lake env lean scripts/Audit.lean`, and Comparator inside the project. [License](LICENSE) · [Credits](docs/CREDITS.md)
