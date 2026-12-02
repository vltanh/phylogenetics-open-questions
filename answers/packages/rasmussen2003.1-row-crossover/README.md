# Normalization-preserving PSO–EA crossover

This package gives uniform and multiple-point position crossovers for the fixed-topology profile-HMM swarm of Rasmussen and Krink. It proves exactly which scalar masks commute with row normalization for all parents and gives a linear graph test for termination under every row mask.

- [Draft paper (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Original source, prior work and scope](RESEARCH.md)
- [Executable crossover and support-graph replay](checks/verify.py)
- [Lean statements](lean/RowCrossover/) and [standalone Palomar source](submission/README.md)

Run `python3 checks/verify.py` here. The check uses rational raw positions and finite transition supports. It enumerates all masks for each pair of support tables and checks every recovered failing mask directly. The replay checked 18,148 row masks and 8,279 parent-pair/start combinations.

Lean `v4.37.0-rc1`, Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, and transitive revisions are pinned. The five Lean proofs are unfinished. Lean compilation and Comparator execution are deferred.

Thomas Kiel Rasmussen and Thiemo Krink posed the question. The-Anh Vu-Le directed the work. OpenAI Codex drafted the criterion, proofs, checks and Lean statements.
