# Claimed — farach1995.1: one-sided infinity-norm additive tree fitting

For nonnegative rational dissimilarities and nonnegative tree edges, deciding
whether a tree dominates the input with maximum increment at most 4 is NP-complete.
This reduction maps SAT to width at most 4 and UNSAT to width at least 33/8,
establishing NP-hardness of every approximation ratio strictly below 33/32.
The main package records the published resolution and proves centering identities.
[Main question package](../../README.md).

- [Draft manuscript (LaTeX)](docs/paper.tex)
- [Literature and selection audit](RESEARCH.md)
- [Lean definitions](lean/OneSided/Defs.lean) and [proofs](lean/OneSided/Main.lean)
- [Palomar challenge/solution and metadata](lean/palomar/OneSided/)
- [Independent witness-layout check](checks/verify.py)

The literal/clause gadget layout comes from Agarwala et al. (1999), who solve the
two-sided problem. The variant adapts those gadgets using nonnegative clipping and a rooted
shared-path soundness argument. Earlier repository notes record this derivation
as open. [Round 2](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/research/notes/GENE_TREE_ESTIMATION_ROUND2.md),
[agglomeration selection](../../../eickmeyer2008-geometry.3-agglomeration-counts/docs/SELECTION.md).

| Paper | Lean declaration |
|---|---|
| Clipping and protected intervals | clip_complete, guarded_interval |
| Variable decoding | false_choice |
| Small-product propagation | propagate_small |
| Clause-radius bound | small_radius |
| Full relaxed decoding | relaxed_sound |
| Encoded clipped matrix soundness | clipped_sound |
| Exact decision equivalence and gap transfer | gap_transfer |

The manuscript supplies the matrix and witness layout used as a premise of
`gap_transfer`, the representation of trees by shared-path lengths and the
complexity argument. The pinned Lean build and local axiom audits passed for
all eight targets with `propext`, `Quot.sound` and `Classical.choice`. The
Challenge contains eight intentional proof holes.

## Reproduction

```sh
python3 checks/verify.py
cd lean
python3 scripts/sync_submission.py
lake exe cache get
lake build
lake env lean scripts/Audit.lean
cd ../docs
latexmk -pdf paper.tex
```

Definition and statement synchronization, exact witness checks, Palomar metadata
v0.4 validation and the manuscript PDF build passed. Comparator and NanoDa
validation remain pending, along with human review.
