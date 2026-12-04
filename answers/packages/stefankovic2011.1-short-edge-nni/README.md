# The next likelihood term on short-edge NNI plateaus

The paper derives the next coefficient for the optimized
fixed-model JC4 likelihood of a pure short-edge generating tree.
It gives a quadratic test on each of the five-leaf crossing
plateaus and a sufficient condition for fast heat-bath NNI
mixing. Equal generating edge coefficients tie at both
orders. The unrestricted mixing question remains open.

[Draft paper](docs/paper.pdf) · [Original question, §4](https://doi.org/10.1137/100790550)

Run `python3 checks/verify.py` for 900 exact pruning comparisons,
all 15 five-leaf NNI neighborhoods, all eight crossed moves, and
128 exact checks of the profile's quadratic derivative condition.
The checker uses only the standard library. An exploratory search
over short-edge weights and labeled topologies on 5 to 8 taxa
found no certified strict population NNI trap. Its numerical
optimization of the next coefficient leaves those larger cases
unresolved.

The standalone Palomar archive includes the TeX and PDF, source
checker, and draft Lean matching the model definitions and main
theorems. Lean 4.37.0-rc1 and Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned.
Nine theorem proofs remain unfinished. Lean and Comparator were
deferred.
