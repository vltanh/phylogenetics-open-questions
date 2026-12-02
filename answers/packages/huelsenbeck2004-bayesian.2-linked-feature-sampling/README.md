# Sampling phylogenetic parameter links across data blocks

[Paper (PDF)](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone Palomar source](submission/source.tar.gz)

The draft treats each family of model parameters as having its own partition of prespecified data blocks. The prior-conditional birth/death kernel updates the links for one block of one family. It changes the dimension by creating or removing a group. Its acceptance test uses that block's likelihood only. A full-prior refresh provides a convergence guarantee when the likelihood is bounded.

For product partition weights, a ranked subset transform computes the exact conditional normalizers in $O(n^2 2^n)$ arithmetic operations after the group integrals are available. The same table supplies exact conditional partition draws and all posterior co-assignment probabilities. Integrals and within-group parameters can be handled separately. The method gives an exact target and transition, without claiming a rapid mixing bound from local moves alone.

Huelsenbeck, Larget and Alfaro ask for posterior integration over arbitrary links across data partitions in their Discussion, p. 1132. Neal's Algorithm 5 and the site-level SDPM1/SDPM2 models of Wu, Suchard and Drummond are explicit antecedents. The draft treats fixed input blocks, separately linked families, and an exact collapsed group update. [Posing paper](https://doi.org/10.1093/molbev/msh123) · [Neal](https://doi.org/10.1080/10618600.2000.10474879) · [Wu, Suchard and Drummond](https://doi.org/10.1093/molbev/mss258)

Run `python checks/verify.py` to check the 1,020 subset normalizers and the 246 exact finite conditional flux equalities. The check also compares co-assignment weights with direct partition enumeration. The five unfinished Lean proofs are identified in `lean/LinkedFeatures/Proof.lean`. The Lean formulation states detailed balance and minorization on the conditional state space, and the identities used by the subset algorithm. Runtime and the full phylogenetic application are described in the paper. Lean compilation and Comparator are deferred.

John P. Huelsenbeck, Bret Larget and Michael E. Alfaro posed the question. The-Anh Vu-Le directed the new result. OpenAI Codex prepared the proof, checks and Lean statements.
