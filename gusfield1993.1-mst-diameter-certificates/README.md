# Sharp certificates for MST evolutionary trees

**Question:** [`gusfield1993.1`](https://doi.org/10.1007/BF02460299), on computing a better approximation guarantee for the evolutionary-tree method from a particular sequence input.

**Result:** If the observed strings have metric MST weight `M` and diameter `D`, every evolutionary tree spanning them has weight at least

\[
B_0=\frac{M+D}{2}.
\]

Thus the terminal MST has certified approximation ratio at most `2M/(M+D)` when the denominator is positive. This is at most Gusfield's `2(k-1)/k` guarantee, and is strictly smaller exactly when `M < (k-1)D`. When `M = D`, the MST is optimal, including the all-zero case.

The paper proves that `B_0` is the strongest universal lower bound using only `k`, `M`, and `D` on the stated pseudometric domain. A stronger certificate uses supplied terminal cuts and can certify additional instances exactly. These are applications and refinements of established metric-Steiner methods; no publication-priority claim is made for a new general Steiner-tree technique. See [SOURCE_AUDIT.md](SOURCE_AUDIT.md).

## The cut strengthening

Choose nontrivial terminal cuts with nonnegative weights `lambda_i`. Their weighted cut matrix `c` must satisfy `c(x,y) <= d(x,y)` for every terminal pair. Let `N` be the MST weight of the residual matrix `r = d-c`, and let `R` be its maximum entry. Then

\[
B_\lambda=\sum_i\lambda_i+\frac{N+R}{2}
\]

is another lower bound. The residual need not satisfy the triangle inequality: shortcutting uses the original metric before residual costs are introduced. The checker returns `max(B_0, B_lambda)` and the corresponding MST approximation guarantee.

For the matrix

```text
0 2 5 3
2 0 3 5
5 3 0 2
3 5 2 0
```

the MST weight is `7`, the diameter is `5`, and the base bound is `6`. Singleton cuts at the second and fourth terminals, each of weight `2`, give residual MST weight `1` and maximum entry `5`. The strengthened bound is `7`, certifying that the MST is optimal.

For a supplied finite cut family, weight selection has an LP formulation with an MST separation oracle. The included optional numerical optimizer proposes weights; a separate exact rational stage repairs and checks them. Neither numerical LP optimality nor a polynomial iteration bound is claimed for that implementation.

## Actual strings and the scope of sharpness

The metric bounds allow arbitrary ancestral labels and unrestricted tree topology. The explicit sequence extremizers use **unit insertions and deletions**, equivalently substitution cost `2`. With `m >= 1` distinct small-leaf symbols of length `a` and two further symbols of length `b`, where `0 <= a <= b`, the observed homopolymers have

\[
M=2ma+2b,\qquad D=2b,\qquad \mathrm{OPT}=ma+2b.
\]

The lower bound applies to every tree in the full space of ancestral strings; the empty-centred string tree attains it. The alphabet has `m+2` symbols, so this is a growing-alphabet sharpness construction. It does not establish arbitrary-size sharpness over a fixed DNA or protein alphabet, or under unit substitution cost. Rational extremal parameters are realized after a common integer scaling.

Zero-length homopolymers can coincide. The proofs transfer MST and diameter values through noninjective isometries and explicitly restore missing labels with zero-cost edges. In that boundary case, `m+2` counts input occurrences rather than distinct observed strings.

For additive terminal metrics, true tree splits recover the weight of the abstract realizing tree. **Actual string optimality additionally requires a string-labelled tree attaining that weight.** Additivity of the terminal matrix alone does not supply ancestral strings.

## Files and use

- `docs/paper.tex`, `docs/paper.pdf`: paper, proofs, source context, and formalization boundaries.
- `lean/MSTCertificates/`: complete Lean proof drafts, including actual edit scripts and string extremizers.
- `lean/palomar/MSTCertificates/`: independent Challenge, Solution, Comparator configuration, and formalization metadata.
- `checks/certificate.py`: exact rational certificate computation, with optional weight proposals.
- `checks/verify.py`, `checks/results.json`: independent finite checks and recorded results.
- [PAPER_TO_LEAN.md](PAPER_TO_LEAN.md), [VERIFICATION.md](VERIFICATION.md): statement correspondence and validation scope.
- `submission.zip`, [SUBMISSION.json](SUBMISSION.json): portable submission package and digest. No external submission has been made.

Run the exact examples from this directory:

```sh
python checks/certificate.py checks/rectangle.json
python checks/certificate.py checks/homopolymers.json
python checks/verify.py
```

Input may contain a rational distance `matrix` and weighted `cuts`, or a list of `strings`. Supply rational entries as strings such as `"1/3"` to preserve their intended exact value. String distances use the insertion/deletion model above. The original matrix is checked for nonnegativity, symmetry, zero diagonal, and the triangle inequality.

Optional optimization requires SciPy:

```sh
python checks/certificate.py checks/rectangle.json --singleton-cuts --optimize
```

The optional solver affects certificate strength only. Every reported bound is recomputed with exact rational arithmetic. When all distances vanish, the checker reports a zero lower bound and `null` for the undefined ratio.

## Verification status

**Reviewed draft, uncompiled.** No Lean compilation, kernel checking, transitive axiom audit, Comparator run, or NanoDa run is claimed. The 27 Challenge placeholders are intentional; the proof library and Solution have no intentional proof holes. All ten numbered mathematical results have matching targets.

Recorded checks cover 225 string-pair distances, 70 homopolymer families including zero radii, 32 graph-MST cases checked against 1,160 spanning trees, 54 weighted-tree cut decompositions, a nonmetric residual, and an LP proposal rechecked rationally. Invalid-input rejection and the all-zero ratio boundary are also checked. These finite checks support the implementation and transcription; they do not establish the infinite theorems.

The paper-to-graph representation argument, general separation-based LP complexity, Python implementation correctness, and operation/bit complexity are outside the Lean targets. The result does not give a uniform approximation factor bounded away from two for unrestricted alignment, or a statistical guarantee about inferred homology.
