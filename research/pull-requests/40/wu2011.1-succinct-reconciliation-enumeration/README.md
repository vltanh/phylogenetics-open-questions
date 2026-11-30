# Logarithmic amortized enumeration of bounded-duplication reconciliations

**Question `wu2011.1` (2011).** Enumerate nearly optimal reconciliations more
efficiently in Wu–Zhang's vertex-map model, with the complete D-i/D-ii
duplication rule.

## Result

After preprocessing, the proposed algorithm enumerates all `N` maps within
the duplication budget in **O(N log(m+1)) arithmetic/RAM operations**, for
`m` gene vertices. It maintains one mutable map and outputs parent references
plus one-coordinate edits. The bound is **amortized**, not worst-case delay.
Full `m`-entry map output still costs at least linear time per map.

The improvement also holds for arbitrary **nonnegative integer weights** on
gene-vertex duplications. Zero weights are allowed. Tree size, budget slack,
and label multiplicity are unrestricted.

The key observation is that a move's cost increment is stored independently
of the remaining budget. A budget change is a query parameter. Editing one
gene image changes at most five candidate keys: its own, its parent's, its
sibling's, and its two children's. A segment tree finds the first affordable
coordinate in a suffix and repairs those keys in logarithmic time. The
traversal never enters an excluded full map.

The concrete binary-lifting implementation has preprocessing cost
`O((m+n) log(n+1))` and working space `O(n log(n+1)+m+m*hS)`, with `n` species
vertices and species height `hS`. These are exact-integer operation counts;
no bit-complexity bound for arbitrary weights or growing output IDs is claimed.

## Deliverables and verification status

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean proof drafts](lean/SuccinctGDL/) and [nine Palomar targets](lean/palomar/SuccinctGDL/).
- [Executable stream enumerator](checks/enumerate.py),
  [independent verifier](checks/verify.py), and [results](checks/verification.json).
- [Source and proof-scope audit](docs/AUDIT.md).

The mathematical arguments and Lean source were reviewed within the agent
team. **Lean compilation and Comparator execution were not performed**, as
per the requested draft workflow. The implementation was independently
checked on **8,568 instances and 21,369 outputs**. Proof files and Solution
contain no `sorry`, `admit`, `axiom`, or `native_decide`. Challenge placeholders
are intentional. Packaging is ready for submission preparation; machine
verification and Palomar acceptance are not claimed.

| Paper result | Lean statement |
|---|---|
| Legal move test and preservation | `Gene.canRaise_iff_strict`, `Gene.raised_reconciles` |
| Full cost change from two local scores | `Gene.cost_change_eq_increment` |
| Nonnegative weighted increments; unit increments 0–2 | `Gene.increment_nonnegative`, `Gene.unit_increment_bounds` |
| At most five candidate repairs, for arbitrary edits and undo | `Gene.scope_card_le_five`, `Gene.key_update_outside`, `Gene.repairedKeys_eq` |
| Exact first in-budget successor | `first_child_spec`, `firstEligible_none_iff` |
| Termination including zero-cost steps | `potential_drop` |
| Exactly `2N−1` queries and at most `10(N−1)` point repairs | `VisitForest.traversal_counters` |

The canonical NMC traversal tree is prior work of Wu–Zhang. The segment-tree
runtime and Python loop implementation are paper-level arguments; the Lean
drafts prove the concrete local model, exact index specification, and abstract
operation counts. The formal query's finite filter is a specification, not
the fast implementation. No extracted verified program is claimed.

## Run

```sh
python checks/verify.py
python checks/enumerate.py \
  --species '[[["A","B"],"C"],"D"]' \
  --gene '[[["A","A"],"B"],"C"]' --extra 2
```

The first JSON record contains the LCA map. Every later record names an
earlier parent record and one changed coordinate. Gene and species vertices
are numbered in preorder. `--weights` accepts an integer list in gene
preorder, including leaf positions (leaf weights have no effect).
`--full` reconstructs and stores every explicit map for reference, with
`O(m)` extra work per output and output-dependent memory.

When machine verification is desired:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/check_statements.py
lake env lake comparator --config=palomar/SuccinctGDL/comparator.json --json
```

Lean/Mathlib are pinned to `v4.37.0-rc1`; the dependency manifest is included.

## Prior work and remaining questions

Wu and Zhang's [2011 paper](https://doi.org/10.1186/1471-2105-12-S9-S7) gives
the canonical tree and an `O(mN)` bound. The present draft directly addresses
the stated boundary and mass-invalidation obstacles. It does not establish
constant amortized time, logarithmic worst-case delay, or an analogous
result with transfer events. General reconciliation-graph enumeration is
credited to the literature, including
[Wang et al. (2022)](https://pmc.ncbi.nlm.nih.gov/articles/PMC8845303/).
Novelty remains a research claim pending specialist review.

## Submission bundle

[Palomar source archive](palomar-submission.zip) · [Submission guide](SUBMISSION.md) · [Archive checksum](submission.sha256)
