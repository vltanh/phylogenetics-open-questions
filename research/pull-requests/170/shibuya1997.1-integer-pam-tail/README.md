# Exact integer-PAM alignment tails

**Result status: Partial.** See [STATUS.md](STATUS.md) for the established result, unresolved part of the original question, and decision to move on.

**Question:** `shibuya1997.1`, Shibuya–Imai (1997), exact parametric alignment in PAM distance rather than interpolation between two score matrices.

**Result:** a finite description of every optimal canonical alignment at every positive integer distance, in the model below: an exact finite prefix followed by at most two fixed optimizer graphs, one for each parity. Nonnegative spectra give a constant tail. A strictly positive reversible two-state example proves that period two can be necessary.

This is a partial answer to the catalogue question. The elementary dominant-term and Bellman arguments are classical; priority of the alignment-specific reduction and certificate interface remains subject to specialist literature review.

## Supported model

The input comprises any finite collection of finite strings; an entrywise positive, row-stochastic real-algebraic matrix `P`; a positive algebraic stationary distribution `π`; and a supplied exact real diagonalization `P = U diag(λ) V`, with `UV = VU = I`. Scores are unrounded log odds `log((P^t)[a,b] / π[b])` for integers `t ≥ 1`. Affine gap-opening and extension factors are fixed positive algebraic numbers, and SP pair weights are nonnegative rationals. Double-gap columns are deleted from each pairwise projection before gap runs are counted.

Clearing pair-weight denominators and exponentiating converts each alignment score into a finite product of matrix-entry polynomials. Expansion gives a finite sum `Σ c·b^t` with signed real bases. On either parity, bases become squares. Equal squared bases must be grouped, including cancellations between `b` and `−b`.

For a nonzero grouped polynomial with leading term `a·R^m`, let `C` be the sum of absolute lower coefficients and choose `q < 1` bounding every lower base divided by `R`. A certificate `C·q^N < |a|` proves the sign for all `m ≥ N`. This gives all comparisons, including ties, beyond a finite cutoff.

## Complete optimizer certificates

The prototype builds the complete alignment DAG with consumed positions and per-pair affine-gap history. On each parity, backwards dynamic programming chooses a suffix polynomial `F_v`. For every edge `e: v → u`, it checks the margin

`F_v − w_e·F_u`.

Each margin is identically zero or has a positive dominant-term certificate. Terminal potentials equal one, and each nonterminal has a symbolic zero-margin successor. These local conditions imply both the global bound and attainment. Because all edge factors are positive, **every optimal path is exactly a path of zero-margin edges**. The certificate checks one margin per graph edge, preserving all ties without listing every alignment.

The DAG and expanded polynomials can be large; no general polynomial time, polynomial transient, or polynomial certificate-size claim is made.

## Sharp examples

For `P = [[1/4, 3/4], [3/4, 1/4]]`, stationary distribution `(1/2,1/2)`, gap factors `1/2`, and strings `A` and `AB`, there are exactly five canonical paths. Matching the first `A` has weight `(1 + (−1/2)^t)/2`; matching the later `B` has weight `(1 − (−1/2)^t)/2`; each all-gap path has weight `1/8`. The later match is the unique winner at every odd distance, and the earlier match at every positive even distance. Convergence of the transition matrix therefore does not imply stabilization of its optimal alignments.

A nonempty transient occurs with the symmetric matrix having eigenvalues `1,1/2`, strings `A` and `B`, and gap factors `3/4`: two all-gap paths tie for the optimum at `t=1`, and the paired path is uniquely optimal for every `t≥2`.

## Run the exact rational prototype

Python 3 standard-library arithmetic uses `fractions.Fraction`; no floating-point tolerance is used.

```sh
python3 checks/pam_tail.py --times 6
python3 checks/verify.py
```

The CLI prints the entire uncertified prefix and both certified tail graphs. `--times` sets a minimum displayed horizon; it cannot truncate the required prefix. Each graph records all optimal outgoing column masks, and a representative alignment is also displayed.

For another rational instance:

```sh
python3 checks/pam_tail.py instance.json --times 10
```

The JSON has `model`, `sequences`, and optional `pair_weights` fields. Model fields are `alphabet`, `P`, `U`, `V`, `eigenvalues`, `stationary`, `gap_open_factor`, and `gap_extend_factor`. Use integer values or rational strings such as `"3/4"`. Pair weights follow the row-pair order `(0,1), (0,2), …, (k−2,k−1)`; they default to one. The constructor checks positivity, stochasticity, stationarity, and the exact spectral identities.

The recorded finite checks cover 33 alignment instances, 215 exact time comparisons, 872 matrix-entry comparisons, 468 polynomial checks, and 20 rejected malformed certificates. They compare complete optimizer path sets, including ties, with direct enumeration using matrix powers. These finite checks support the prototype; they do not establish the general theorems by themselves.

## Paper, proof draft and submission package

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Primary-source and scope audit](docs/LITERATURE.md).
- Lean source modules in [`lean/IntegerPAM`](lean/IntegerPAM).
- Independent Palomar statement interface in [`lean/palomar/IntegerPAM`](lean/palomar/IntegerPAM).
- Exact verification results in [`checks/verification.json`](checks/verification.json).

The Lean statements establish spectral and finite-product identities, positive-base dominance, finite-family optimizer tails, local-to-global DAG certificate soundness, and the literal five-path alternating witness. The general alignment-to-product encoding, complete affine DAG construction, exact algebraic-number routines, and backwards certificate-generation implementation are external preparation. The formal Bellman result checks the raw local certificate conditions and derives the all-path conclusion; it does not assume that conclusion.

**Status:** mathematically and statically reviewed Lean proof drafts; **no Lean compilation or kernel checking has been performed**. Comparator/NanoDa verification and external Palomar submission have not been performed. The rational prototype is implemented; a general real-algebraic implementation and a machine refinement proof of the Python code are not supplied. Human line-by-line review remains outstanding.

Continuous distance, rounded integer PAM tables, nonreal or nondiagonalizable spectral models, negative pair weights, and practical scalability remain outside this result.

## Sources and credit

Shibuya and Imai, *New Flexible Approaches for Multiple Sequence Alignment*, J. Comput. Biol. 4(3), 385–413 (1997), [DOI](https://doi.org/10.1089/cmb.1997.4.385), §4.3.2 of the [author preprint](https://www.hgc.jp/~tshibuya/papers/jcb97preprint(FMA).pdf), printed p.20. Troffaes's [2004 primary paper](https://backoffice.biblio.ugent.be/download/295012/451390) studies uncertain evolutionary-distance intervals and undominated pairwise alignments, a different output problem.

The user directed the research. OpenAI ChatGPT agents prepared the draft, prototype and proposed formalization. No unrecorded model-version identifier or human verification is asserted.
