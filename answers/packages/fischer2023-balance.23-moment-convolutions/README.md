# Fast exact Colless moments under PDA

For any fixed moment order, the algorithm computes the exact Colless moments for all taxon counts through a prescribed bound. It splits pairs of child subtree sizes into dyadic blocks and evaluates each block by polynomial multiplication. It gives finite sums for the mean and variance of the uncorrected and corrected indices in the original uniform labelled model. [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [algorithm](checks/moments.py)

| Question | Coverage |
|---|---|
| fischer2023-balance.23 | Claimed. Corollary 2 computes the finite variance for every positive number of taxa. The earlier catalogue manuscript already gives a complete finite sum. |
| fischer2023-balance.22 | Claimed. The same corollary gives the mean. The earlier catalogue manuscript has a linear-time algorithm for all means. |
| fischer2023-balance.25 | Claimed. Scaling both raw moments by the appropriate powers gives the exact corrected variance and mean. The cases of one and two taxa use the handbook's zero convention. |

Rogers derived recurrences for Colless imbalance under the uniform and ERM models. Blum, François and Janson gave asymptotics and the plane-tree bridge for the uniform model. The earlier catalogue manuscript gave finite binomial sums and a D-finiteness theorem. Here the new contribution is an explicit convolution algorithm and an operation count for evaluating moments of any prescribed order. [Rogers, pp. 2028–2029](https://doi.org/10.1111/j.1558-5646.1994.tb02230.x) · [Blum et al., Theorem 4](https://doi.org/10.1214/105051606000000547) · [prior catalogue result](https://github.com/vltanh/phylogenetics-open-questions/tree/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/drafts/fischer2023-balance.22-pda-colless)

## Reproduction

Run `python3 checks/check.py`. The function `totals(N, d)` returns integer arrays indexed by moment order and internal vertex count. Divide each numerator by the corresponding zeroth-order count to get the raw moment. A tree with 10 leaves has internal size 9. Build the PDF from the package directory with `tectonic -X compile docs/paper.tex`.

The Lean project has ten targets. Eight implementation proofs are unfinished. The two remaining proof scripts, all definitions and the Challenge/Solution pair are uncompiled. [Source bridge](docs/AUDIT.md) · [Lean statements](lean/MomentSweep/Results.lean) · [Palomar source files](lean/palomar/MomentSweep)

To run the deferred checks, use the pinned toolchain from the `lean` directory. Complete the unfinished proofs before expecting the axiom check to pass.

~~~sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/MomentSweep/comparator.json
~~~
