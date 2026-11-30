# Sharp multistate recovery from every score-two character

**Question:** `fischer2018.4`, the multistate extension asked in
[Fischer (2019)](https://doi.org/10.1016/j.ympev.2019.03.013).

The [paper](docs/paper.pdf) proves the following mathematical statement. For every
alphabet of at least three states and every binary tree on at least five taxa,
the alignment containing **every labelled character of parsimony score exactly
two on that tree** has that tree as its unique maximum-parsimony optimum. This
holds among binary and unresolved competitor trees. It covers three-state,
DNA/RNA, and larger alphabets, with no upper bound on the number of taxa.

The five-taxon threshold is sharp. On four taxa, either other binary topology
has score smaller by `r(r−1)`. Adding constant or source-score-one columns with
arbitrary nonnegative weights preserves recovery for `n ≥ 5`; the complete
at-most-two alignment ties all three quartet topologies when `n = 4`.

**Verification status:** this is a mathematical research draft with a
source-reviewed, uncompiled Lean draft. The new finite split counting and the
conditional score-representation theorem have complete Lean proof text with no
proof holes. The graph-to-split and low-score parsimony representation bridges
are proved or explained in the paper and remain explicit hypotheses in Lean.
The package does **not** claim that the full graph theorem is formalized or
kernel checked. No Palomar submission or accepted receipt is claimed.

## What is new

Let `d` be the number of competitor splits missing from the source tree. Let
`W` be the number of source-only three-state partitions consisting of one
singleton and two nonsingleton blocks. A uniform split-deck count proves

`2W ≥ (n−3)d`.

Binary characters can save the competitor at most `r(r−1)d`, whereas these
three-state partitions cost it at least `r(r−1)(r−2)W`. Thus the labelled score
gap is at least

`r(r−1)((r−2)W−d)`.

This is positive for `n ≥ 6, r ≥ 3`, and already for `n ≥ 5, r ≥ 4`.
The fifteen five-taxon trees satisfy the stronger `W ≥ 2d`, closing the last
ternary case. The proof does not invoke the binary score-two recovery theorem.

The key finite result is more general than a tree statement. For compatible
finite split systems `S,U`, with all missing sides internal, the number of
missing oriented sides times `n−3` is at most twice the number of missing
leaf-erasure deck entries. A missing split can be repaired by deleting at most
three leaves, and each erased side has at most two original preimages.

## Exact formal scope

[Theorem 5.1 in the paper](docs/paper.pdf) matches
[`multistate_recovery_local`](lean/MultistateParsimony/Recovery.lean). Its input
consists of literal finite split systems and natural-valued source/competitor
score tables. The source score-two columns are finite filters of those tables;
the witness map is the literal three-block singleton partition.

Its hypotheses are all explicit:

- source split compatibility, internality of missing sides, a nonempty split
  difference, equal deck cardinalities, and `n ≥ 5`;
- the stronger five-taxon deck bound when `n = 5`;
- binary score one exactly for a displayed split, and nonconstant binary
  columns having competitor score at least one;
- source score-two ternary columns having competitor score at least two;
- source-only deck entries having two nonsingleton remaining sides;
- a singleton ternary partition having score two exactly when its binary
  remainder is displayed in the leaf-erasure deck.

The singleton fiber bound is proved directly from partitions. It is not an
additional hypothesis in the main local-score theorem. The five-taxon bound is
also a concrete `Fin 5` theorem; transporting it along an arbitrary relabelling
is part of the stated representation boundary.

The remaining bridges to the graph theorem are listed individually in
[VERIFICATION.md](VERIFICATION.md). They include the full split/deletion ranks,
the elementary low-score characterizations, alphabet multiplicities, and
unresolved-tree refinement. No surrogate or capped parsimony score is used.

## Independent checks

[`checks/verify.py`](checks/verify.py) constructs labelled graph trees and uses
Fitch recursion independently of the Lean finite-set proof. A second evaluator
minimizes directly over assignments to internal vertices on sampled characters.
The recorded run in [checks/results.json](checks/results.json) passed:

| Check | Cases |
| --- | ---: |
| Binary graph trees on four, five, and six taxa | 123 |
| Ordered tree pairs on those taxon sets | 11,259 |
| Fitch evaluations of two-/three-state partitions | 13,344 |
| Direct internal-extension cross-checks | 120 |
| Labelled score-gap checks, `r = 3,4,20` | 33,777 |
| Literal five-taxon ordered-pair certificates | 225 |
| Additional deterministic split pairs through 40 taxa | 60 |

The smallest competitor-source score differences were:

| Taxa | Three states | Four states |
| ---: | ---: | ---: |
| 4 | −6 | −12 |
| 5 | 6 | 36 |
| 6 | 18 | 84 |

These checks support the finite cases and expose multiplicity mistakes; they
do not prove the theorem for arbitrary taxon counts.

## Layout and submission package

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`:

- `docs/paper.tex`, `docs/paper.pdf`: manuscript and rendered draft.
- `lean/MultistateParsimony/`: definitions, repairs, incidence counting,
  literal singleton partitions, score bounds, finite endpoints, and recovery.
- `lean/palomar/MultistateParsimony/`: standalone Challenge, standalone Solution,
  Comparator configuration, and v0.4 metadata.
- `lean/scripts/`: exact-source synchronization and a prepared axiom audit.
- `checks/`: independent graph, extension, and finite-set computations.

The Palomar project path is
`fischer2018.4-multistate-parsimony-uniqueness/lean`. Both standalone files import
only Mathlib and contain the same definitions. The Solution contains all the
library proof bodies, rather than importing an independently defined copy of
the score structures. Comparator is configured for 24 target declarations.

Lean and Mathlib are pinned at `v4.37.0-rc1`, with immutable dependency revisions
recorded in the manifest. [SUBMISSION.md](SUBMISSION.md) lists the files, completed
checks, and remaining formal validation commands. The bundle is assembled for
review and submission; compilation, kernel checks, Comparator, and NanoDa have
not been run.

```sh
python3 checks/verify.py
python3 lean/scripts/sync_submission.py
```

Rebuild the paper with `latexmk -pdf -interaction=nonstopmode -halt-on-error
paper.tex` from `docs/`.

## Prior work and remaining questions

The original question and the 2023–2026 binary-alignment literature were screened;
details and links are in [SOURCES.md](SOURCES.md). No earlier theorem with this
multistate scope and sharp threshold was located. That is a literature-screen
result, not a guarantee of priority. No source author has been contacted.

This answers the complete score-two multistate case. General multistate score
`k ≥ 3`, arbitrary sampled alignments, and a useful sparse reconstruction
algorithm remain outside this result. A stronger leaf-deletion inequality may
improve the quantitative margin but is not used in the proof.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI ChatGPT (GPT-6 Astra Pro) developed
the argument and draft, with independent agent review and computations. No
human peer review is claimed. Apache-2.0, under the repository [license](../LICENSE).
