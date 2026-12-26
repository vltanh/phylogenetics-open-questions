# Distinct unweighted MaxCL-1 is APX-complete

This partial answer to the positive-level MaxCL question settles the level-one case. A loopless digraph with m arcs gives exactly 9m distinct triplets. The maximum displayed count is 8m plus the source maximum acyclic subgraph optimum. The reduction decodes every competing level-one network and has L-reduction constants (17, 1). [Original question, §7](https://doi.org/10.1142/S0219720009004308) · [Manuscript](docs/paper.pdf)

The occurrence bounds give a restricted hardness result when all but two taxa occur at most nine times. The reduction family has a 17/18 approximation and a matching threshold assuming the Unique Games conjecture. The extension to higher fixed levels and the dense-input case remain open.

Run python checks/unweighted_reduction.py checks/example-unweighted-input.json --check to construct a literal one-gall network and check the displayed score by its switchings. [Executable](checks/unweighted_reduction.py) · [Example output](checks/example-unweighted-output.json)

Lean proves the actual set size and score, the scaffold and rank repair for all gall codes, the canonical realization, the occurrence counts, and the approximation inequalities. The manuscript gives the directed-network interpretation, the weighted-to-unweighted hardness transfer, and the external complexity results. Run lake build from lean/ with the pinned toolchain. Lean, NanoDa, and verified Con-Ron accepted all 18 original targets. [Lean proofs](lean/TripletHardness) · [Source archive](submission.zip)
