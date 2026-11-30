# Hard-polytomy reconciliation profiles and order structure

Partial progress on **doyon2008.3**, also recorded as **doyon2009.3**. The
package extends exact reconciliation counting to arbitrary hard species
splits, retaining **binary duplication events**. Gene vertices of degree
greater than two can only be simultaneous speciations.

**Verification status:** the Lean proof drafts have been reviewed at source
level, but have **not been compiled**. No Lean-kernel or Comparator acceptance
is claimed. The independent Python checks pass. These are research drafts,
with no source-author endorsement or independent human review.

## Results

- A concrete, finite cell-map model with an exact local/global ancestor
  equivalence. Every speciation child has a unique forced daughter branch;
  two children cannot use the same species daughter.
- Correct canonical losses: `degree(species vertex) − gene arity` at a
  retained speciation and `degree(species vertex) − 1` at each skipped split.
- Exact joint duplication/loss coefficients, including dominated pairs,
  with a canonical product decomposition of actual gene-vertex mappings.
- Actual hard reconciliation maps are closed under pointwise cell-rank
  minimum and maximum. The rank encoding is injective; three-sample
  coordinate medians give feasible optimal consensus for the stated rank
  distance.
- A standard-library Python implementation computes exact sparse profiles,
  enumerates maps without duplicates and samples uniformly using exact
  integer counts. Species aggregates use `O(|G||S|)` semiring operations
  once ancestry/LCA data are available. Polynomial arithmetic and literal
  path costs are additional.

The general semiring recurrence, exact coefficients, local daughter and loss
identities, and concrete order closure have Lean proof drafts. The optimized
aggregate traversal, asymptotic resource argument, Python implementation and
sampling program semantics are **not formalized**. Their mathematical arguments
and precise boundary are stated in the paper.

## Files

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Concrete definitions](lean/HardRecon/Defs.lean) and
  [main imports](lean/HardRecon/Main.lean).
- [Palomar Challenge](lean/palomar/HardRecon/Challenge.lean),
  [matching Solution](lean/palomar/HardRecon/Solution.lean),
  [Comparator configuration](lean/palomar/HardRecon/comparator.json), and
  [metadata](lean/palomar/HardRecon/formalization.yaml).
- [Executable](checks/hard_reconciliation.py), [independent checks](checks/verify.py),
  [literature audit](docs/LITERATURE.md), and [proof correspondence](docs/ALIGNMENT.md).

## Run the algorithm

```sh
python3 checks/hard_reconciliation.py checks/example.json --pin-root --enumerate
python3 checks/hard_reconciliation.py checks/example.json --pin-root --sample 5 --seed 17
python3 checks/verify.py
```

The example has species tree `((A,B,C),D)` and gene tree `((A,A),D)`.
With the root pinned at the species LCA it has two maps: one duplication and
either two or four canonical losses.

Input leaves are strings and internal nodes are JSON arrays with at least
two entries. Species leaf names are unique; gene names may repeat. By
default the root cell is free and there is no ancestral stem. `--pin-root`
selects Doyon's LCA-root convention; `--stem` adds one ancestral species
edge. Neither option creates binary resolutions of an unresolved input.

The checker compares **972 instances** against whole-map enumeration using
all ancestor pairs: **666 valid maps**, **595 nonzero profile coefficients**,
**3,092 concrete min/max pairs**, and **822 valid sampled outputs**. It also
counts explicit missing-daughter sets independently. Sample validity does
not test uniformity; the exact integer-count sampling argument is in the paper.

## Formal checks to run after source review

```sh
cd lean
python3 scripts/sync_challenge.py --check
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/HardRecon/comparator.json
```

Lean/Mathlib are pinned to `v4.37.0-rc1`; the manifest locks Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Challenge placeholders are
intentional. The proof libraries and Solution contain no proof holes or new
axioms. The submitted theorem signatures share theorem-free canonical
definitions. Comparator and kernel checks are configured but have not run.

## Remaining question

This does **not** settle general nonbinary reconciliation. A soft gene
polytomy is an unknown binary history; a hard gene multifurcation here is
a single simultaneous speciation. Counting resolutions, counting maps after
contracting resolutions, inferring ILS, and Vernot's combined-loss model are
different tasks. Existing soft-resolution algorithms are credited explicitly.
No catalogue row should be marked fully solved or kernel-verified on this
package's evidence.

## Submission bundle

[Palomar source archive](palomar-submission.zip) · [Submission guide](SUBMISSION.md) · [Archive checksum](submission.sha256)
