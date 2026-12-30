# Exact reversible-model reconstruction of population size and speciation times

The [manuscript](docs/paper.pdf) studies a homogeneous reversible
molecular clock with one common population parameter. Two pair
distributions from unequal ages recover the normalized substitution
generator. Two distinct nonzero spectral decay rates then identify the
population parameter and the pair ages.

The one-rate F81 family has a common age-shift ambiguity in its pair
distributions. An observable third contrast resolves that ambiguity
for at least three stationary states and for asymmetric binary F81,
including a star. The broader MAPCL extension remains Partial.

The [reference implementation](algorithm/reconstruct.py) provides
`reconstruct_reversible(pairs)` and
`reconstruct_f81(pair12, pair13, triple123)`. It takes population
probabilities and checks the reconstructed moments and pair marginals
within numerical tolerance. Install its NumPy and SciPy dependencies
with `python -m pip install -r algorithm/requirements.txt`.

Run `lake build` in `lean/`. The [verified targets](lean/palomar/ReversibleTimes/comparator.json)
cover literal pair and triple integrations, the matrix-log inverse,
the two-rate inverse, the F81 classification and the third-contrast
inverse. A finite outgroup delay leaves a positive chance of an
unfinished ingroup. The bound in the [proof map](docs/FORMALIZATION.md)
controls the resulting error in single-site probabilities. The paper
uses sampling consistency and ultrametric reconstruction to apply
the inverses to the clock quartet.

Run `python -B checks/verify.py` from the package directory for numerical
quadrature and literal pruning tests. After the Lake build, run
`python -B checks/comparator.py` for the transitive axiom check and
kernel comparison.

The [standalone archive](submission.zip) contains the manuscript,
reference implementation, and Lean package. Verify it with
`sha256sum -c submission.sha256`.
