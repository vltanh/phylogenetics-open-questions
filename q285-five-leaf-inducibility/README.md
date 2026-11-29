# Five-leaf inducibility and balanced side branches

[Research manuscript](paper.pdf) · [TeX source](paper.tex)

**Q285 remains open.** For the rooted binary tree formed by a leaf and a balanced quartet, the certified lower bound is now **0.24715502760578219**. A thirteen-block spine gives an exact rational witness. The published upper bound of 0.2471566 leaves a gap below 0.00000158. [Dossou-Olory and Wagner, previous construction](https://doi.org/10.23638/DMTCS-21-4-13) · [Brosch and Puges, Table 3](https://doi.org/10.1007/s10107-025-02305-1)

The inducibility is exactly the supremum over spines whose side branches are continued by balanced splits. Any subtree of mass at most six sevenths of the host can be replaced by such a balanced block without losing density. Every finite spine with positive real block masses has score strictly below the inducibility. Splitting its first side branch into successive blocks of relative masses 1/8 and 7/8 increases its score. This rules out the previously proposed four-block extremizer, including its algebraic choice of masses.

## Proof correspondence

| Module | Formal content |
| --- | --- |
| [FiveLeaf.lean](FiveLeaf.lean) | Taxon subsets as Boolean assignments, suppression of empty branches, exact induced-shape counts and the quartic split contribution |
| [Spine.lean](Spine.lean) | The polynomial split gain, the six-sevenths threshold, domination by an integral spine and the finite sampling error |
| [Realization.lean](Realization.lean) | Actual finite hosts realizing prescribed integral block sizes and a quantitative error estimate |
| [Variational.lean](Variational.lean) | Equivalence to sampling without replacement and the exact supremum over spine scores |
| [RealSpines.lean](RealSpines.lean) | Integer approximation of positive real weights, real-mass cutoff, explicit root refinement and strict nonattainment on every finite spine |
| [Certificate.lean](Certificate.lean) | The thirteen-block construction, its exact rational score and the strict decimal bound |
| [Audit.lean](Audit.lean) | Kernel axiom inventory for the main results |

The definition of inducibility uses limits of the ordinary five-taxon frequency along growing sequences of rooted binary hosts. The theorem correspondence at the end of the manuscript records the hypotheses of the formal results. The prior semidefinite upper bound and the numerical optimization that suggested the masses are external to the Lean proof.

## Reproduce

Run these commands from this directory with the pinned Lean toolchain and the sibling q185-leaf-induced-growth project available.

```sh
lake build
python3 verify.py
```

The default build checks the rational certificate and prints the axioms of the main theorems. The standalone Python check uses exact arithmetic and independently verifies the counting identity on every five-taxon subset of all 187 shapes with five through ten leaves.
