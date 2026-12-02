# Exact small multilocus coalescent quantities and a strict spatial Markov gap

Research draft for [`simonsen1997.2`](../../../questions/simonsen1997.2.json).
Simonsen and Churchill ask in Section 8, p. 57, for exact calculations
beyond two sampled sequences and two loci. Their unlabelled lineage
process uses a constant population size, pair merger rate one, and
adjacent recombination rates in units of 2N generations.

The draft gives an exact finite Laplace transform, all joint moments of
the locus heights, and the first-resolution probabilities. It computes a
three-locus product moment with equal rates in a sample of two sequences,
and the exact two-locus covariance in a sample of three. For the
two-sequence, three-locus case with arbitrary positive interval rates,
the true probability that all three heights tie strictly exceeds that
of the spatial Markov distribution built from the exact adjacent pair
laws. Equality holds if either interval rate is zero.

- [Draft paper in TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Exact reference calculation](checks/verify.py), [bivariate coefficient
  data](checks/diagonal-polynomials.json), and [recorded replay](checks/results.json).
- [Lean statements](lean/LocusHeights/Main.lean) with eight explicit
  unfinished proofs and no added axioms. The finite algebraic statements
  cover fixed-locus projection, generator row sums, and the explicit
  probability and moment formulas. Continuous-time probability and
  passage from the process to the finite solves are developed in the
  manuscript. Lean and Comparator compilation were deferred.
- [Standalone Palomar source archive](palomar-source.zip). Lean
  `v4.37.0-rc1` and Mathlib commit
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned.

Run the full exact certificate using Python 3 and its standard library.

```sh
python3 checks/verify.py
python3 checks/verify.py --rates 1 2
python3 checks/verify.py --sample 3 --rates 1 --powers 1 1
```

The second command lists exact first-resolution probabilities, using
bit masks to label subsets of loci. The third gives the raw product
moment. The covariance subtracts the product of the marginal means,
`16/9`. The finite calculation concerns tree heights and does not
retain the labels used to recover tree topologies. State counts grow
quickly with the number of sequences and loci.

The-Anh Vu-Le directed the work. OpenAI Codex derived the results,
wrote the draft, and prepared the reference calculations and Lean
statements. Simonsen and Churchill are credited for the original
question and ancestry model. The manuscript credits the earlier
exact transform and phase-type methods and the spatial approximation
used for comparison.
