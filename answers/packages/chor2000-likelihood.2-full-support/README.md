# Full-support CFN likelihood and the infinite-branch boundary

Research draft for [`chor2000-likelihood.2`](../../../questions/chor2000-likelihood.2.json).
Chor, Hendy, Holland and Penny ask on p. 1539 whether there can be a
continuum of ML points when every observed folded pattern count is
positive. Their likelihood definition includes flip probability
one half and their subsequent finite-branch analysis excludes it.

The data `(9, 6, 6, 27, 6, 2, 2, 6)` have a two-dimensional set
of exact maximizing quartets on the closed parameter cube. The
same phenomenon holds in a certified neighborhood of this vector.
All the maximizing quartets require a saturated internal edge.
For finite branches the supremum is approached but never attained
in this neighborhood. At any number of leaves, finite-branch
critical points are isolated outside a proper algebraic exceptional
set in the empirical frequencies. The existence of an exceptional
full-support finite-branch continuum remains open.

- [Draft paper in TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Exact certificate](checks/certificate.py), [independent checker](checks/verify.py)
  and [recorded replay](checks/results.json).
- [Draft Lean statements](lean/CfnFullSupport/Main.lean) with nine explicit
  unfinished proofs. They cover the positive counts, supporting
  likelihood inequality, robust quartet classification, spectrum
  inverse, rank of data directions, and polynomial ridge condition.
  The general Sard and semialgebraic arguments are in the paper.
- [Standalone Palomar source archive](palomar-source.zip), pinned to
  Lean `v4.37.0-rc1` and Mathlib
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Lean and Comparator
  compilation were deferred.

Run from this package directory with Python 3.10 or later.

```sh
python3 -B checks/certificate.py
python3 -B checks/verify.py
```

The certificate also accepts eight explicit positive integer counts
using `--counts`, in the original bit mask order for differences
from leaf 4. It reports the exact closed-cube optimum when the
normalized frequencies fall within the proved neighborhood.

Chor, Hendy, Holland and Penny posed the question. The-Anh Vu-Le
directed the project. OpenAI Codex derived the results and prepared
the paper, exact checks and Lean draft.
