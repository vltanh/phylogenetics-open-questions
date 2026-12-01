# Five-leaf inducibility and balanced side branches

[Research manuscript](paper.pdf) · [TeX source](paper.tex)

**Question dossouolory2019-inducibility.1 remains open in exact form.** The inducibility of the rooted tree formed by a leaf and a balanced quartet now lies strictly between **0.24715502760578219 and 0.24715504013**. Its value rounded to seven decimal places is **0.2471550**. A thirteen-block spine gives the lower bound. A piecewise-linear upper bound for the one-dimensional optimization gives the other endpoint. The rational endpoints differ by less than 0.00000001253. The previous four-block value was about 0.247071501785 and the published level-11 semidefinite upper bound was 0.2471566. [Dossou-Olory and Wagner, previous construction](https://doi.org/10.23638/DMTCS-21-4-13) · [Brosch and Puges, Table 3](https://doi.org/10.1007/s10107-025-02305-1)

The inducibility is exactly the supremum over spines whose side branches are continued by balanced splits. Any subtree of mass at most six sevenths of the host can be replaced by such a balanced block without losing density. Every finite spine with positive real block masses has score strictly below the inducibility. Splitting its first side branch into successive blocks of relative masses 1/8 and 7/8 increases its score. This rules out the previously proposed four-block extremizer, including its algebraic choice of masses.

For any positive mesh size $m$, a rational dynamic program gives an interval of width $9720/(16807m)$. Its lower endpoint converges to the inducibility. The Python function `grid_interval(m)` computes both endpoints using integer numerators and a quadratic number of arithmetic operations.

## Proof correspondence

| Module | Formal content |
| --- | --- |
| [FiveLeaf.lean](FiveLeaf.lean) | Taxon subsets as Boolean assignments, suppression of empty branches, exact induced-shape counts and the quartic split contribution |
| [Spine.lean](Spine.lean) | The polynomial split gain, the six-sevenths threshold, domination by an integral spine and the finite sampling error |
| [Realization.lean](Realization.lean) | Actual finite hosts realizing prescribed integral block sizes and a quantitative error estimate |
| [Variational.lean](Variational.lean) | Equivalence to sampling without replacement and the exact supremum over spine scores |
| [RealSpines.lean](RealSpines.lean) | Integer approximation of positive real weights, real-mass cutoff, explicit root refinement and strict nonattainment on every finite spine |
| [Certificate.lean](Certificate.lean) | The thirteen-block construction, its exact rational score and the strict decimal bound |
| [BellmanUpper.lean](BellmanUpper.lean), [BellmanMesh.lean](BellmanMesh.lean) | The upper-bound inequalities on real clade masses and the passage from a mesh to a bound on all hosts |
| [BellmanCheck.lean](BellmanCheck.lean), [BellmanSound.lean](BellmanSound.lean) | Rational Bernstein coefficient checks and their soundness throughout each destination interval |
| [BellmanConvex.lean](BellmanConvex.lean), [BellmanBoxes.lean](BellmanBoxes.lean), [BellmanBoxSound.lean](BellmanBoxSound.lean) | Convex polygonal interpolation and exhaustive subdivision of the transition triangle |
| [BellmanData.lean](BellmanData.lean), [BellmanNumbers.lean](BellmanNumbers.lean) | The 1,070-knot rational table, subdivision hints and their kernel verification |
| [BellmanResult.lean](BellmanResult.lean) | Exact rational upper bound, two-sided enclosure and axiom inventory |
| [GridRate.lean](GridRate.lean), [GridDynamic.lean](GridDynamic.lean) | Rational grid recurrence, attainability, uniform two-sided error bound and convergence at growing mesh size |
| [Audit.lean](Audit.lean) | Kernel axiom inventory for the main results |

The definition of inducibility uses limits of the ordinary five-taxon frequency along growing sequences of rooted binary hosts. The theorem correspondence at the end of the manuscript records the hypotheses of the formal results. The prior semidefinite upper bound and the numerical choices of masses and mesh are external to the Lean proof. Both new bounds depend only on verified polynomial identities, inequalities and the deposited rational data.

## Reproduce

Run these commands from this directory with the pinned Lean toolchain and the sibling clifton2025.3-leaf-induced-growth project available.

```sh
lake build
python3 verify.py
```

The default build checks the rational certificate and prints the axioms of the main theorems. The standalone Python check uses exact arithmetic and independently verifies the counting identity on every five-taxon subset of all 187 shapes with five through ten leaves. It then checks all 571,915 Bernstein transitions directly, independently of the rectangle compression used in Lean.

The December 1, 2026 integration replay passes the original v4.35 build, including the full rational table certificate. [The enforcing audit](scripts/FullAudit.lean) checks all 836 declarations of this project with only standard axioms. Original mathematical sources and pins are unchanged; the verified sibling growth project remains the local dependency. [Executed evidence](checks/kernel-verification.json).
