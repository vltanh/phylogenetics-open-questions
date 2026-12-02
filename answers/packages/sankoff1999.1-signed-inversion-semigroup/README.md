# A two-rate breakpoint model for random signed inversions

Research draft for [`sankoff1999.1`](../../../questions/sankoff1999.1.json).
Sankoff and Blanchette ask on p. 307 whether a Kimura-type
semigroup can improve the equal-input approximation to signed
successor data from random inversions.

At a uniform stationary signed genome, the two-rate model has a
quadratic short-branch error. The best equal-input fit has a
linear error. The explicit error formulas cross exactly once. A
linear quartet invariant has a controlled error under the actual
hidden inversion process. Ignoring the successor sign yields an
exact equal-input Markov projection, and an exact-state model
of tagged positions evaluates signed patterns from arbitrary
fixed root genomes as well.

- [Draft paper in TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Finite-state reference](checks/semigroup.py), [independent checker](checks/verify.py)
  and [recorded replay](checks/results.json).
- [Draft Lean statements](lean/SignedInversions/Main.lean) with fourteen
  explicit unfinished proofs. They cover exact projections, the
  generator and comparison identities, crossover, and quartet
  calculations. The manuscript develops the continuous-time
  process, spectral decomposition and full tree coupling.
- [Standalone Palomar source archive](palomar-source.zip), pinned to
  Lean `v4.37.0-rc1` and Mathlib
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Lean and Comparator
  compilation were deferred.

Run from this package directory using Python 3.10 or later.

```sh
python3 -B checks/semigroup.py --genome-size 4 --time 1 4 8 9 12
python3 -B checks/verify.py
```

Time is the expected number of inversions on the branch.
The CLI compares exact stationary conditional pair laws using
a rational Poisson truncation with a certified error. The error
reported includes rounding the displayed decimals. In the
Python interface, `pattern_probability` conditions on a uniform
or supplied root word, and returns a rational value with a
certified truncation error.

The signed approximation and the quartet guarantee use a
uniform stationary root. For four genes the fixed two-rate
model is closer up to a time between eight and nine. The
best equal-input fit is closer beyond that time. Evaluating
statistical error from dependent successors in individual
genomes and benchmarking biological data remain outside
the expectation results.

Sankoff and Blanchette proposed the problem and inversion
model. The-Anh Vu-Le directed the project. OpenAI Codex
derived the pair and quartet results, produced the checks,
and drafted the paper and Lean statements.
