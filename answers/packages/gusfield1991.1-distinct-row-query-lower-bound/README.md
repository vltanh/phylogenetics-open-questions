# Distinct taxa do not reduce perfect-phylogeny query complexity

This directory addresses **`gusfield1991.1`**, the question in Section 1.3 of
[Gusfield (1991)](https://doi.org/10.1002/net.3230210104): does the linear
entry-query lower bound for deciding binary perfect phylogeny survive the
promise that all rows represent different character sets?

**Verified:** the complete Lean project builds, the axiom audit uses only
`propext`, `Classical.choice`, and `Quot.sound`, and Palomar Comparator accepts
all four submitted statements. Both the Lean default kernel and the independent
Nanoda kernel accept the solution. See the
[successful CI job](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46270754720/job/141370894995)
and [verification receipt](checks/lean-verification.json).

The result is affirmative throughout the feasible dimension range with at
least four rows. It also extends to unknown ancestral states and to finite
randomized mixtures.

## Results

For every **`n ≥ 4` and `m ≥ n − 1`**, define the explicit matrix

```text
B(i,j) = 1 exactly when i ≤ min(j,n−2), with indices starting at zero.
```

Its rows are distinct and its column supports are nested, so it is a positive
perfect-phylogeny instance.

| Recognition problem | Deterministic queries required on B | Expected queries with error at most ε |
| --- | ---: | ---: |
| Rooted, all-zero ancestral state | `(n−2)m−1` | `(1−2ε)((n−2)m−1)` |
| Unrooted, ancestral state unknown | `(n−2)m−2` | `(1−2ε)((n−2)m−2)` |

The randomized statement concerns a finite mixture of deterministic adaptive
query trees, with arbitrary nonnegative real seed probabilities summing to one.
For every fixed `ε < 1/2`, it gives a linear lower bound. Repeated queries are
allowed and counted.

The dimensional qualification is necessary: the formalization also proves
that a rooted-compatible matrix with distinct rows has `n ≤ m+1`. For
`n > m+1`, the distinct-row promise alone therefore permits immediate rejection.

These are lower bounds in the matrix-entry access model. They do not determine
the exact worst-case number of queries, or the complexity of packed-word access
or approximate property testing.

## Proof

There are `(n−2)m−1` explicitly parameterized entries whose individual reversal
preserves distinct rows and produces the three gametes `11,10,01` on two columns.
All but one of them also produce `00`, giving the unrooted obstruction. The
modified row has a one followed by a zero, whereas every original row is
nondecreasing, which proves that the reversal creates no duplicate row.

A correct adaptive query tree must visit every such entry on `B`: otherwise
the original matrix and its one-entry modification follow the same transcript
and receive the same answer. For randomization, couple the two runs with the
same seed. Failure to inspect the changed entry forces an error on at least
one input, so each sensitive entry is visited with probability at least `1−2ε`.

The proof library contains these matrix and algorithm arguments explicitly;
the lower bound is not obtained by assuming a generic sensitivity certificate.

## Paper and Lean

- [Draft paper](docs/paper.pdf), with [LaTeX source](docs/paper.tex).
- [Definitions](lean/DistinctRows/Defs.lean): actual Boolean matrices, the two
  compatibility criteria, the construction, and adaptive query trees.
- [Feasible dimensions](lean/DistinctRows/Dimension.lean): the injection into
  `Option (Fin m)` proving `n ≤ m+1`.
- [Construction and counts](lean/DistinctRows/Staircase.lean).
- [Distinctness and gamete witnesses](lean/DistinctRows/Sensitivity.lean).
- [Adaptive transcript argument](lean/DistinctRows/Queries.lean).
- [Finite randomized mixtures](lean/DistinctRows/Randomized.lean).
- [Main theorems](lean/DistinctRows/Main.lean).

The principal deterministic statement is:

```lean
theorem rooted_query_lower_bound {n m : ℕ}
    (hn : 4 ≤ n) (hm : n - 1 ≤ m)
    (t : QueryTree (Cell n m)) (ht : Correct RootedCompatible t) :
    (n - 2) * m - 1 ≤ t.cost (flatten (staircase n m))
```

The paper and formalization use the published equivalent column-support and
gamete characterizations of perfect phylogeny as their definitions of
compatibility. The graph-to-characterization equivalence is cited background;
every new numbered mathematical statement has a theorem map in the paper.

## Verification

Lean and Mathlib are pinned to `v4.37.0-rc1`.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/DistinctRows/comparator.json
cd ..
python3 checks/verify.py
```

The independent Python check covers 35 dimension pairs and 2,436 individual
reversals. Its [report](checks/verification.json) is supporting evidence; the
Lean theorems cover every dimension in the stated range.

## Palomar package

Use `gusfield1991.1-distinct-row-query-lower-bound/lean` as the project path.

- [Challenge](lean/palomar/DistinctRows/Challenge.lean): standalone definitions
  and the four main statement types, with intentional proof placeholders.
- [Solution](lean/palomar/DistinctRows/Solution.lean): the same statement types
  proved from the library, with no placeholders.
- [Comparator configuration](lean/palomar/DistinctRows/comparator.json).
- [Submission metadata](lean/palomar/DistinctRows/formalization.yaml).

The synchronization script checks that the standalone definitions and all four
challenge/solution statement types exactly match the proof library. Comparator
also checks the standalone statements against the solution and validates its
proofs with both kernels. The axiom audit imports the proofs and solution,
never the challenge. The package is ready for Palomar submission; it has not
been submitted by this workflow.

## Research status

This is an AI-assisted research draft. The claimed answer is the original
rooted distinct-row entry-query question, with the explicit dimension condition;
the unrooted and randomized theorems strengthen it. The exact query complexity
and other input-access models remain separate questions. Targeted primary-source
searches found the original question and no subsequent resolution, but expert
review of novelty and the formal statement's interpretation is still needed.
