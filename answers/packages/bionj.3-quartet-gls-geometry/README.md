# When BIONJ and generalized least squares agree on a quartet

Research draft for [`bionj.3`](../../../questions/bionj.3.json).
For a given covariance on all six distances, the four-taxon BIONJ
join and the GLS residual comparison agree on every input exactly
when the two quartet contrasts have the isotropic covariance in
the paper. Every anisotropic covariance gives a strict disagreement
with nonnegative branch lengths near a positive star. For corrected
binary symmetric distances at a star, at least three pendant
lengths must agree for the selectors to agree on every input.

- [Draft TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Exact quartet fitter](checks/quartet_gls.py),
  [rational example](checks/example.json), [independent dense checker](checks/verify.py)
  and [verification results](checks/results.json).
- [Lean proofs](lean/BionjQuartetGls/Main.lean) of all nine target statements
  and the [standalone Palomar source archive](palomar-source.zip).
  The source pins Lean `v4.37.0-rc1` and Mathlib commit
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Lean, nanoda and con-ron
  accepted all nine targets in Comparator with standard Lean axioms.

The Lean results cover the final quartet join and the two-dimensional
contrast model with one common frozen covariance. The manuscript develops
the projection from six distances, the lift to strict metrics with positive
pendants, the binary-star sampling argument, and the local GLS calculation
at a degree-four vertex.

Run from the package directory with Python 3.10 or later.

```sh
python3 -B checks/quartet_gls.py checks/example.json
python3 -B checks/quartet_gls.py checks/example.json --construct
python3 -B checks/verify.py
```

Input distances are ordered `01, 02, 03, 12, 13, 23`.
Supply a symmetric positive definite matrix under `covariance` or
four positive binary star excesses under `star_excesses`.
The three fits constrain the internal edge to be nonnegative.
The program returns the four pendant estimates for each,
which show when the unrestricted pendant optimization already
satisfies nonnegative lengths. Its constructed metrics have
strictly positive fitted pendants for all three resolutions.
The same frozen covariance is used for each comparison.

Olivier Gascuel posed the question. The-Anh Vu-Le directed the work.
OpenAI Codex developed and checked the comparison and prepared the
paper, executable and Lean formalization.
