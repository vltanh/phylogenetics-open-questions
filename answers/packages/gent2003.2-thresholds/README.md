# Least feasible rooted supertree depth matrices

Moore and Prosser's CPBuild replaces backtracking over pair labels by polynomial bounds propagation. Their Theorem 4 and Section 4.3.1 establish a worst-case quartic time bound; the implicit ultrametric matrix constraint uses quadratic space in the number of leaves. This supplies the more efficient constraint encoding requested by Gent et al. [Original formulation, Section 3, p. 841](https://doi.org/10.1007/978-3-540-45193-8_63) · [Published resolution, pp. 921–922](https://doi.org/10.1613/jair.2580)

The [manuscript](docs/paper.pdf) gives a sparse threshold solver for arbitrary mixtures of rooted triples, hard fans and absolute pair-depth intervals. It reports infeasibility or the componentwise least feasible matrix. The time bound is `O(n²+(H+1)(n+b+m) log(2n))` for depth horizon H, n taxa, b specified intervals and m ternary observations. The output itself has quadratic size. When H, b and m are linear in n, the bound is nearly quadratic. The time dependence on an arbitrary externally supplied binary-encoded H is pseudopolynomial. [TeX](docs/paper.tex) · [Solver](checks/thresholds.py)

## Verification

Run `python3 checks/verify.py`. An independent matrix scan compared feasibility and every element of the returned minimum on 2,450 input profiles. It included every assignment of absent, resolved or hard fan to all three-taxon supports for n=3,4 at several horizons, plus seeded conflicting observations and intervals through five taxa. The check treats both feasible and infeasible outcomes exactly.

The [Lean results](lean/ThresholdCP/Results.lean) prove nesting and soundness of the threshold closures, the equivalence between acceptance and feasibility, the componentwise minimum, and the doubling bound. The closure is the intersection of the admissible equivalence relations. The manuscript proves the event-queue implementation, matrix reconstruction, full running time, and tree extraction. Run `lake build` in `lean/` to build all five [Palomar targets](lean/palomar/ThresholdCP/).

The [standalone source archive](submission.zip) includes the manuscript, checker, Lake project, pinned dependencies, Challenge, Solution, metadata, and license. OpenAI Codex developed the threshold solver, manuscript, and formalization for the Formal Phylogenetics project. Moore and Prosser developed CPBuild. Gent, Prosser, Smith, and Wei posed the efficiency question. Ng and Wormald developed OneTree.
