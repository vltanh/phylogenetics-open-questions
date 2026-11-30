# Claimed — farach1995.1: one-sided infinity-norm additive tree fitting

**Mathematical status: Claimed**, pending independent review. A complete negative answer to the
original polynomial-time question unless P=NP, with an additional constant-factor
inapproximability gap. **Lean status: uncompiled, source-reviewed draft.** Not kernel verified.

- [Draft manuscript (LaTeX)](docs/paper.tex)
- [Literature and selection audit](RESEARCH.md)
- [Lean definitions](lean/OneSided/Defs.lean) and [proofs](lean/OneSided/Main.lean)
- [Palomar challenge/solution and metadata](lean/palomar/OneSided/)
- [Independent witness-layout check](checks/verify.py)

For nonnegative rational dissimilarities, deciding whether a tree dominates the input
with maximum increment at most 4 is NP-complete. The reduction maps SAT to width at
most 4 and UNSAT to width at least 33/8; hence every approximation ratio strictly below
33/32 is NP-hard. This is not a claim about metric inputs or about the ultrametric
problem.

The literal/clause gadget layout comes from Agarwala et al. (1999), who solve the
two-sided problem. The new contribution is the one-sided clipping and robust rooted-product
soundness proof. Unlike uniform pendant subtraction, the proof never creates a negative
edge. Earlier repository notes [round 2](../../../../research/notes/GENE_TREE_ESTIMATION_ROUND2.md)
and [agglomeration selection](../../../eickmeyer2008-geometry.3-agglomeration-counts/docs/SELECTION.md)
explicitly parked this bridge; this draft resolves that specific gap.

| Paper | Lean declaration |
|---|---|
| Clipping and protected intervals | clip_complete, guarded_interval |
| Variable decoding | false_choice |
| Small-product propagation | propagate_small |
| Clause-radius bound | small_radius |
| Full relaxed decoding | relaxed_sound |
| Encoded clipped matrix soundness | clipped_sound |
| Exact decision equivalence and gap transfer | gap_transfer |

The Lean proof has the same constants and inequalities as the manuscript.
The source witness construction is an explicit premise of gap_transfer; the
paper supplies its concrete matrix and layout. The standard 3-SAT and LP
complexity facts and graph-to-rooted-product representation are not formalized.
No unproved statement is asserted as an axiom. The Challenge has intentional
sorry placeholders. A complete proof script is present in Main and Solution,
but has not been executed. Neither the draft nor the label implies machine
certification or novelty beyond the documented searches.

## Reproduction

```sh
python3 checks/verify.py
cd lean
python3 scripts/sync_submission.py
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/OneSided/comparator.json
cd ../docs
latexmk -pdf paper.tex
```

The source package follows the reference package structure, with standalone
Challenge/Solution, Comparator settings, metadata and audit script. A Lean build,
axiom audit, Comparator replay and manuscript PDF build are still required before
formal submission. No human review or author endorsement is asserted.
