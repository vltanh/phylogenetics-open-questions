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

**Verification status.** Lean, NanoDa and verified Con-Ron accepted all 46 targets. The main formal result compares exact minimum-cut scores for finite split systems. The manuscript supplies the graph representation, deletion rank, alignment reindexing and refinement arguments.

## General-score continuation

**Partial checkpoint:** for every `k ≥ 2`, a complete mathematical argument gives
unique recovery when `n ≥ k+3` and the alphabet is sufficiently large, with an
explicit bound linear in `n` for fixed `k`. At `n=k+2`, the source instead
maximizes its own alignment score, and every distinct binary competitor beats
it when `r ≥ k`. [The proof and exact checks](docs/general-score.md)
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

The [manuscript](docs/paper.pdf) states the graph and alignment-sum arguments. The earlier interface theorems remain
intermediate lemmas; the final theorem constructs their fields from the
minimum-cut definition.

## Reproduce the checks

Run `python3 checks/verify.py` and `python3 checks/verify_multicut.py` from this directory. The multicut checker independently compares 22,140 partitions on 123 labelled trees. For the higher-score argument, run `python3 checks/verify_general_k.py` with NumPy installed. Build the proofs with `lake build` from `lean/`. Run `python3 lean/scripts/sync_submission.py` to check the standalone Challenge and Solution against the library.
