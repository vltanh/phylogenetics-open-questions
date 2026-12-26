# Exact tolerance selection in least-squares-parsimony tree growth

Answer package for [makarenkov1999.1](../../../questions/makarenkov1999.1.json). The [paper](docs/paper.pdf) gives an exact tolerance path for the authors' proposed first-stage MW rule. It preserves the old tree during each trial, minimizes weighted distance error for every remaining taxon, and chooses the shortest pendant among candidates within the selected residual gap. The paper also characterizes ties under sparse exact observations and gives a continuous-budget alternative. [Source audit](docs/sources.md)

The exact Python 3.10+ reference runs the proposed one-seed growth rule. Each insertion reports its edge, position, residual, pendant length, and the stage's tolerance breakpoints. It uses only the standard library. `grow` takes integer-labelled taxa and a table of pair distances and nonnegative weights. The seed is a supplied positive-distance pair. Missing entries are zero-weight observations. The accompanying demonstration shows a tolerance threshold at which the next taxon changes.

```sh
python scripts/pendant_tolerance.py
python checks/verify.py
```

The checker compares coefficients and optima with direct residual sums and first-order convex certificates, enumerates discrete tolerance paths and sparse exact placements, and tests recovery of complete additive matrices. [Recorded counts](checks/results.json)

The pinned [Palomar source archive](palomar-source.zip) contains the paper, reference implementation, checker and Lean sources. All nine Solution targets passed the pinned build, axiom audit and Comparator with Lean, NanoDa and verified con-ron. The sparse placement proofs use the geometric projection laws proved in the manuscript. The manuscript also gives the tree traversal and budget-interval algorithms.
