# Exact recoding tests and the complexity of choosing lumpable alphabets

**Question:** `veraruiz2014.1`, evolutionary models and model selection, gene-tree estimation.
Vera-Ruiz et al. (2014) ask to extend nucleotide lumpability tests to amino acids
([original paper](https://doi.org/10.1186/1471-2105-15-S2-S8), Introduction, p. 2).

**Status:** candidate mathematical results, agent-reviewed and checked by exact finite arithmetic.
The Lean proof draft has **not been compiled or checked by Lean's kernel**. It contains no proof
placeholders outside the intentionally unsolved Palomar challenge. No person has reviewed this
AI-generated manuscript or proof, and no external Palomar submission has been made.

## Results

1. **Every finite alphabet:** an exact conditional test of a prescribed recoding. It conditions on
   the original source sequence and the destination-group totals within each source group. All iid
   likelihoods in the resulting finite fibre are equal, so the upper-tail randomization test has
   finite-sample size at most its nominal level, with zero counts and ties allowed. This is an
   explicit application of classical conditional randomization, not a claim to invent it.
2. **Complete structural classification:** for
   `Q = 11ᵀ − N I + ε xxᵀ`, a partition is lumpable exactly when every block has zero `x`-sum or
   `x` is constant within every block. With three or more coordinate values, a binary partition
   is lumpable exactly when its two block sums vanish.
3. **Explicit selection barrier:** add the three coordinates
   `A+1, −B, B−(2A+1)` to a positive SUBSET SUM input of total `A`, target `0 < B < A`.
   The resulting positive symmetric rate matrix has a binary lumpable recoding exactly when the
   subset-sum instance is solvable. Its distance from the equal-input generator can be made
   arbitrarily small by a rational scaling. This gives NP-completeness for **variable alphabet
   size**, using classical SUBSET SUM NP-completeness. It does not assert hardness for fixed 20 states.

The results are in [docs/paper.pdf](docs/paper.pdf), with [LaTeX source](docs/paper.tex).
The original question's generalization has an exact finite-pair formulation here. Empirical power
comparison with the fitted reversible likelihood-ratio test, efficient inference for large
margins, and recoding selection using the same data remain open in this package.

## Why this question, and what was excluded

The original question is an explicit 2014 theoretical extension with a direct twenty-state use.
The repository's main directory list and PR audit did not show an earlier attempt at
`veraruiz2014.1`. The 2022 sequel is still DNA-specific. We excluded the already-known generic
row-sum criterion and the chi-square degrees-of-freedom formula from novelty claims. The new
algebraic contribution is the complete perturbation classification and restricted binary-selection
reduction; the exact-test component makes the authors' proposed alphabet extension concrete.

The source audit also checked the 2003 optimal-refinement algorithm, the 2026 coalescence paper,
and the 2026 Eulerian-quotient hardness result. They concern distinct tasks or model restrictions.
This is not an exhaustive guarantee of novelty. See [docs/literature.md](docs/literature.md).

## Reproduce the exact checks

From this directory:

```bash
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
```

The checks use Python's `fractions.Fraction`, not floating-point tolerances. They cover:

- 14,004 matrix/partition instances against the complete classification;
- 732 positive integer subset-sum instances against the explicit binary-recoding reduction;
- positivity, symmetry, zero row sums, and the promised perturbation bound;
- a genuine 20-state construction with block sizes 11 and 9;
- all 64 outcomes and 15 conditional fibres of a six-site example, comparing the count-table
  algorithm with direct sequence enumeration and checking every attainable p-value threshold.

The reference `lumpable` routine checks a prescribed partition in `O(N²)` arithmetic operations
and returns a witness on failure. The exact test enumerator may be expensive for large margins;
no polynomial-in-sequence-length bound is claimed.

## Paper / Lean correspondence

| Paper | Lean declaration | Scope |
|---|---|---|
| Theorem 1 | `Recoding.phylogenetic_exact_conditional_test` | Actual normalized iid likelihood sums over an explicitly defined margin fibre |
| Theorem 2 | `Recoding.rankOne_lumpability_iff` | Every finite state space and partition |
| Theorem 2, binary consequence | `Recoding.binary_lumpability_iff_zero` | At least three distinct perturbation values |
| Theorem 3 | `Recoding.positive_close_binary_reduction` | Concrete encoding, positive rates, distance bound, and exact iff |
| Matrix estimates | `Recoding.rankOne_rate_matrix`, `Recoding.rankOne_entry_error` | Actual full matrix, including its diagonal |

Definitions are in `lean/Recoding/Defs.lean`; proofs are in `Main.lean` and `Conditional.lean`.
All scalars are real. The hardness construction specializes them to exactly representable rationals.
The finite conditional law is proved without asymptotics. Classical CTMC interpretation, averaging
conditional probabilities, and SUBSET SUM NP-completeness are explicit background; this package
does not formalize a continuous-time process construction or Turing-machine complexity classes.

## Palomar package

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`:

- `lean/palomar/Recoding/Challenge.lean`: Mathlib-only challenge with all definitions copied exactly;
- `lean/palomar/Recoding/Solution.lean`: the identical five signatures, using the proof library;
- `comparator.json`: the five targets and permitted standard axioms;
- `formalization.yaml`: v0.4 provenance, scope, review and statement correspondence;
- `lean/scripts/Audit.lean`: intended kernel axiom report after compilation;
- `lean/scripts/sync_challenge_defs.py`: static definition/signature synchronization.

The toolchain and Mathlib are pinned to `v4.37.0-rc1`. The files are prepared for review and
submission, but compilation, comparator execution, and a kernel axiom audit remain to be run.
The deliberate `sorry` terms occur only in the challenge. Source checks are not kernel verification.

## Archive and submission entry point

See [SUBMISSION.md](SUBMISSION.md) for project paths, reproducible checks and optional kernel-validation commands.
The complete source package is [submission.zip](submission.zip), with SHA-256 manifests.
The additional review record is [docs/review.md](docs/review.md).
