# Likelihood certificates for matrix-mixture training

This package partially answers **le2008-mixture.8**. It preserves the
source's mean-rate constraint while certifying likelihood improvement
or bounding the remaining gain in the fixed-tree, fixed-site-rate
training subproblem. A useful new direction can use a single unit-rate
matrix or a balanced pair of matrices of different rates.

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and prior work](SOURCE_AUDIT.md)
- [Exact matrix-bank solver](checks/fit.py), [rational pruning](checks/phylo.py)
  and [verification checks](checks/verify.py)
- [Draft Lean targets](lean/MatrixTraining/Main.lean) and
  [standalone Palomar archive](submission/palomar-submission.tar.gz)

Run with Python 3.10 or later and no external Python packages.

    python checks/fit.py checks/example.json
    python checks/verify.py

Each input context gives a rooted tree, one observed pattern in leaf
index order and its positive count. A JSON null denotes an unobserved
state at that leaf. Provide the fixed site-rate
multiplier folded into the branch lengths. A matrix bank entry has a
mean rate, positive stationary frequencies, and one nonnegative
normalized flux per unordered state pair in lexicographic order.
Use rational strings for scalar parameters. The optional incumbent
names its mixture weights and must have total weight and mean rate one.

The tool encloses the optimal likelihood for at most two bank matrices.
It also bounds the per-site likelihood gain factor over any mixture
of the bank, and reports a one- or two-matrix direction when strict
improvement is certified. A direction can add components when there is
room under the cap. With a positive certified incumbent vector
and the optional continuous cover, the tool bounds gain over the
bounded continuous reversible-matrix family. The cover can be
computationally large. A finite bank does not certify the exact
two-matrix optimum over every continuous matrix.

The package fixes all family trees and site-rate assignments. It does
not benchmark joint optimization on the original protein corpus.
Lean and Comparator runs were deferred. The ten Lean targets have
explicit proof placeholders in the pinned standalone project.

Si Quang Le, Nicolas Lartillot and Olivier Gascuel posed the question.
The Project Lead directed the work, and OpenAI Codex assisted with
the proofs, source review, code, verification, and draft Lean.
See [LICENSE](LICENSE).
