# Exact coordinated-row thresholds for multiple alignment

**Question:** `wang2005-alignment.1` (2005). **Result status: Partial.**

The draft determines exactly how many coordinated row changes can improve a
separated alignment of `p` copies of `A^L` and `q >= p` copies of `B^L`. Both the
number of rows and the common sequence length are unrestricted. An update may
arbitrarily realign any selected rows, preserve the remaining profile after gap
columns are erased, and insert any number of new columns.

For positive rational metric costs (residue-gap cost `G`, mismatch `d <= 2G`), put

```
E0 = 2 G L p q
D  = 2 G p - (2 G - d) q.
```

For `k <= p`, the exact neighborhood optimum is
`E0 + min(0, L k (D - 2Gk))`. For `k >= p`, it is the global optimum `d L p q`.
The attaining update moves zero rows or moves every residue in `k` rows of the
smaller class to the other class's columns. The proof covers **every** new
alignment, including moves that split changed rows across arbitrary new columns.

Thus, for positive `k <= p`, improvement is possible exactly when `2Gk > D`.
With unit costs and balanced groups of size `N`, more than `N/2` coordinated rows
are needed. With mismatch cost 1 and any integer `G >= 1`, choosing `N = 2Gk+1`
gives a budget-`k` local optimum whose cost is exactly `2G` times the global
optimum, for every `L >= 1`.

## Scope

This is an exact characterization of a concrete family, and a limitation on the
proposed bounded-row refinement direction. It does not solve the full design
question or prove computational hardness. The bad starting alignment is supplied;
we do not claim that EGMA's progressive initializer produces it. The result uses
linear per-column gap costs and permits duplicate input words. No claim is made
for EGMA's default matrix, biological performance, affine run-gap costs at general
length, or distinct-input promises.

The primary Wang–Li abstract was inspected. Full-text access failed, so the
multirow suggestion is credited to the catalogue and is not presented as a
directly checked quotation. `SOURCES.md` and `SELECTION.md` record the source and
prior-work audit. General local-search limitations are established background;
the proposed contribution is the exact metric row-budget formula and its
unrestricted multiplicity/length family. Novelty remains subject to specialist
review.

## Contents and verification

- `docs/paper.tex`, `docs/paper.pdf`: five-page mathematical draft.
- `lean/`: concrete finite-set alignment model and complete source proof drafts.
- `lean/palomar/RowBarrier/`: independent Challenge, matching Solution,
  Comparator configuration and v0.4 metadata.
- `checks/solver.py`: exact rational diagnostic for the characterized family.
- Three independent verification approaches: arbitrary-column set partitions,
  literal ordered alignments with row deletion, and an unpruned frozen-profile DP.
- `PALOMAR.md`, source manifest and deterministic `submission.zip`.

**Lean was not compiled or kernel-checked.** These are source-reviewed drafts;
no Comparator, NanoDa, executed axiom audit, external submission or acceptance is
claimed. Proof files and Solution contain no admissions or added axioms. Only
Challenge contains intentional theorem placeholders. The Python implementation
is independently checked but not formally refined to Lean or a machine-cost model.

## Reproduce

```sh
python checks/solver.py 41 41 10 --gap 2 --mismatch 1 --length 5
python checks/verify.py
python checks/independent_singleton.py
python checks/independent_long.py
python lean/scripts/sync_interfaces.py --check
python checks/audit.py
python checks/package.py
```

The example has initial cost 33,620 and global optimum 8,405; budget 10 cannot
improve, whereas budget 11 can. See `VERIFICATION.md` for exact check counts.

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`. Apache-2.0.
The-Anh Vu-Le directed the project; OpenAI Codex and collaborating agents wrote
the draft and performed independent mathematical and computational reviews.
No human line-by-line review is claimed.
