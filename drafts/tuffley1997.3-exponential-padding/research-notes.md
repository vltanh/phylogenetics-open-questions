# Selection and bounded exploratory work

## Selected question

`tuffley1997.3` was selected because it is an old gene-tree theory question with a concrete, quantitative target. Its historical NP-hardness motivation has already been achieved. The remaining exact-recovery padding issue permits a stronger contribution than another small example of ML/MP disagreement: an unconditional exponential lower bound on a uniform eventual threshold.

The productive step was to repeat four site patterns whose leading likelihood coefficients favor the competing quartet, and add one extra split pattern to make the other quartet uniquely most parsimonious. The repeated coefficient advantage survives exponentially many constant sites. Global parameter bounds were then necessary: comparing two chosen branch vectors would not prove that the MP topology loses after optimization. The completed paper handles that optimization over the full cube.

The original broad wording should not be replaced with a stronger interpretation without qualification. Failure at `N=2^m` proves the eventual-threshold lower bound; it does not establish failure at every smaller count. The latter possibility and the sharp exponential rate remain open in this package.

## Parked distance-inference routes

Before the quartet-padding construction was selected, bounded exploratory work considered older distance-inference questions. These explorations supplied no additional claimed theorem or solution.

### Balanced nearest-neighbor interchange consistency

For a proposed target tree metric, balanced minimum-evolution length is linear in the target edge lengths. Being an NNI local minimum can therefore be tested by linear inequalities comparing the candidate's Pauplin vector with all of its NNI neighbors. Floating-point linear-programming searches on small trees did not produce an independently valid wrong local minimum.

An early saved candidate was rejected because the candidate and generating target topology were identical; it was not a counterexample. The search was amended to exclude equal Pauplin vectors. No rational separating certificate, proof of infeasibility for an unrestricted class, or scalable construction was obtained. Numerical absence of witnesses is not a consistency proof. This route was parked when it failed to yield a concrete result within the exploration budget.

Relevant primary references include Desper and Gascuel's 2004 minimum-evolution work, [doi:10.1093/molbev/msh049](https://doi.org/10.1093/molbev/msh049), and the later BNNI-consistency discussion associated with [doi:10.1109/TCBB.2008.37](https://doi.org/10.1109/TCBB.2008.37).

### Neighbor-joining Euclidean safety-radius calculations

A small five-taxon calculation described wrong joining histories by linear inequalities and minimized squared perturbation norm over the corresponding polyhedra. The numerical output suggested a possible normalization discrepancy in a previously reported special-case radius. The literature normalization and the global exact optimum were not settled, so no correction or new radius theorem is claimed. The relevant geometric primary source is [doi:10.1186/1748-7188-3-5](https://doi.org/10.1186/1748-7188-3-5).

## Verification and review record

The padding construction was developed in parallel: one agent supplied and audited the explicit scalar comparison, another developed the finite model and global likelihood envelopes, and an additional agent checked the scalar mathematics and Mathlib API signatures. Exact finite computations were independently compared against a direct pruning calculation. All numbered paper claims were mapped to Lean declarations and the nine Palomar target statements were compared byte for byte.

The pinned Lake build, both nine-target axiom audits, and sandboxed Comparator with NanoDa passed. The Challenge imports the shared definition-only module so it uses the same elaborated definitions as Solution. All nine original signatures match the archived head. The archive’s 26 changed paths were verified byte for byte.
