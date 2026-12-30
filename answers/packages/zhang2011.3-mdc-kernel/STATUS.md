# Scope

The [manuscript](docs/paper.pdf) uses Zhang’s induced-subtree convention.
For the hth most widely sampled gene let d be the number of missing species.
After paying all terminal charges, the residual budget r gives an algorithm
in time `2^(2d + 6 floor(r/h)) poly(L)` for input length L. This covers
arbitrary multiplicities. The quadratic kernel uses complete single-copy
inputs. The W[2] obstruction concerns unrestricted missing taxa.

Lean proves the complete single-copy budget and graft inequalities, factor optimization, Bellman certificates and exponential sum bound. For arbitrary copy numbers it proves a simultaneous representative bound, the terminal offset, the mixed-subclade bound for all projections using one anchor, and the costs of induced leaves and joins. The Pareto and hardness results are published inputs. Assembly of the consensus, enumeration, runtime and Python correctness lie outside the formal proof.
