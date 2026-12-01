# Sharp multistate recovery from every score-two character

**Result: Partial.** The complete score-two multistate case is settled; the general fixed-alphabet, higher-score question remains open.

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

**Verification status:** a mathematical research draft with a source-reviewed,
uncompiled Lean draft. The formal result now evaluates the **unrestricted
minimum number of separating displayed cuts**. It derives all local score
facts and the five-taxon case from structural split conditions. There are no
library or Solution proof holes. Primitive graph representation/ranks, the
graph-to-cut identification, full-alignment reindexing, and unresolved
refinement remain disclosed bridges. No kernel verification, external Palomar
submission, or accepted receipt is claimed.

## General-score continuation

**Partial checkpoint:** for every `k ≥ 2`, a complete mathematical argument gives
unique recovery when `n ≥ k+3` and the alphabet is sufficiently large, with an
explicit bound linear in `n` for fixed `k`. At `n=k+2`, the source instead
maximizes its own alignment score, and every distinct binary competitor beats
it when `r ≥ k`. [The proof and exact checks](research/GENERAL_K_CHECKPOINT.md)
are recorded separately: its new graph/counting steps are not yet drafted in
Lean and are outside the paper and Palomar targets. The general DNA case
remains open.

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

The paper's **Theorem 5.1** matches
[`multicut_recovery_binary_rank`](lean/MultistateParsimony/FiveClassification.lean).
For two different finite split systems on `n ≥ 5` taxa, it assumes only:

- both are terminal-complete, complement-closed, proper, and pairwise compatible;
- each has the binary full-split rank `4n−6`;
- their labelled leaf-deletion decks have equal cardinality.

It proves strict positivity of the exact minimum-cut score difference for
`r ≥ 3`. The source columns are literal score-two filters of that minimum.
No supplied score table, local score axiom, missing-side or witness-validity
assumption, or five-taxon bound remains in this theorem.

The continuation closes the following former formal boundaries:

- minimum-cut attainment; binary score one exactly for displayed splits;
- nonconstant binary and three-state lower bounds;
- singleton three-state score two exactly for a displayed deletion key;
- missing-side internality, valid missing keys, and a nonempty split difference;
- classification of every rank-14 compatible full five-taxon split system
  into one of the fifteen two-cherry systems, with arbitrary taxon relabelling;
- score-two partitions using exactly two or three blocks, and the injective
  alphabet-labelling counts `r(r−1)` and `r(r−1)(r−2)`.

[VERIFICATION.md](VERIFICATION.md) states the remaining primitive graph and
alignment-sum bridges individually. The earlier interface theorems remain
intermediate lemmas; the final theorem constructs their fields from the
minimum-cut definition.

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

The new independent [`checks/verify_multicut.py`](checks/verify_multicut.py)
compares exhaustive edge-subset minima with Fitch for **every observed-state
partition** on those 123 trees. All **22,140** comparisons agree, using **55,776**
edge subsets. All **5,199** score-two partitions have two or three blocks.
It also checks the Boolean-cell and five-taxon classification certificates;
results are in [checks/multicut_results.json](checks/multicut_results.json).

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
  literal singleton partitions, exact minimum cuts, finite endpoints, relabelling,
  structural five-taxon classification, and recovery.
- `lean/palomar/MultistateParsimony/`: standalone Challenge, standalone Solution,
  Comparator configuration, and v0.4 metadata.
- `lean/scripts/`: exact-source synchronization and a prepared axiom audit.
- `checks/`: independent graph, extension, and finite-set computations.

The Palomar project path is
`fischer2018.4-multistate-parsimony-uniqueness/lean`. Both standalone files import
only Mathlib and contain the same definitions. The Solution contains all the
library proof bodies, rather than importing an independently defined copy of
the score structures. Comparator is configured for 46 target declarations.

Lean and Mathlib are pinned at `v4.37.0-rc1`, with immutable dependency revisions
recorded in the manifest. [SUBMISSION.md](SUBMISSION.md) lists the files, completed
checks, and remaining formal validation commands. The bundle is assembled for
review and submission; compilation, kernel checks, Comparator, and NanoDa have
not been run.

```sh
python3 checks/verify.py
python3 checks/verify_multicut.py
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
human peer review is claimed. Apache-2.0, under the repository [license](../../docs/LICENSE).
