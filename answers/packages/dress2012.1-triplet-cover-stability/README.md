# Sharp reconstruction bounds for triplet-cover distances

Catalogue question dress2012.1 asked whether measured distances on a triplet cover identify a positively weighted binary phylogenetic tree. Grünewald, Huber, Moulton and Steel answered yes in 2018, including against unresolved competitors. This project gives quantitative recovery guarantees beyond that identifiability theorem. [Original published solution](https://doi.org/10.1016/j.aam.2018.04.002) · [Draft paper](paper.pdf) · [LaTeX source](paper.tex)

On a fixed tree with n leaves, a cord error of at most ε can amplify to at most **(2n − 5)ε** on any leaf pair. A linear decoder reaches this bound on arbitrary noisy input. The constant is sharp for every n ≥ 3, even for a minimum triplet cover on a caterpillar. A missing cord prevents any topology-independent uniform error guarantee when target internal lengths approach zero.

For target internal lengths at least λ > 0, the draft gives an exact topology threshold λγ(T,L)/2. It computes γ by one finite linear program per rival binary topology. All minimal covers of trees through six leaves give γ in {1/2, 1/3, 1/4}. On the six-leaf caterpillar, 8 of the 192 inclusion-minimal covers reach 1/4. The threshold concerns the largest simultaneous fitting error per candidate. The corresponding minimum discrepancy between their observation vectors is twice that threshold.

## Machine-checked results

| File | Principal result |
| --- | --- |
| [TripletStability.lean](TripletStability.lean) | `fixed_topology_bound` proves the bound on all pairs of an arbitrarily labelled binary tree. Covers supply actual supporting triples. `positive_difference` realizes signed edge changes by positive weights. |
| [Reweight.lean](Reweight.lean) | `two_weightings` compares two explicit assignments of leaf and internal depths on the same tree. |
| [Caterpillar.lean](Caterpillar.lean) | `Caterpillar.sharp` constructs the covering cords and a sharp signed example for each n = m + 3. |
| [Boundary.lean](Boundary.lean) | `Boundary.no_uniform_modulus` proves the missing-cord discrepancy in cut coordinates. |
| [Margin.lean](Margin.lean) | `Margin.exact_threshold` checks sharpness from matching primal and dual witnesses. `Margin.noise_ball_intersection` proves the factor of two. |

The general topology LP theorem uses the published unrestricted identifiability theorem, contraction of zero-length internal edges, and ordinary linear-programming attainment and duality. Those arguments and the explicit linear decoder are in the manuscript. Lean verifies the uniform fixed-tree inequality and sharp family, the boundary inequality, and the LP certificate implications. The separate numerical enumeration checks exact primal and dual witnesses using rational arithmetic.

## Reproduction

From this directory, use the pinned Lean toolchain and Mathlib dependency. The default Lake target builds all five modules.

```sh
lake exe cache get
lake build
python verify.py --max-leaves 6
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The Python checker needs NumPy, SciPy and Python 3.10 or newer. It shares the labelled-tree enumerator of the companion draft [dowden2010.3-definitive-quartets](../dowden2010.3-definitive-quartets/verify.py). The default Python run stops at five taxa. The six-taxon run includes all 104 rivals for each cover on each of the two target shapes. The checker also validates the sharp caterpillar examples through order 40.
