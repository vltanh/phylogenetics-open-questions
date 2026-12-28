# Exact coordinated-row thresholds for multiple alignment

Partial result for [wang2005-alignment.1](../../../questions/wang2005-alignment.1.json).

The row bound determines exactly which row budgets can improve a
separated alignment of `p` copies of `A^L` and `q >= p` copies of `B^L`. Both the
number of rows and the common sequence length are unrestricted. An update may
arbitrarily realign any selected rows, preserve the remaining profile after all-gap
columns are erased, and insert any number of new columns.

For rational residue-gap score `G >= 0` and mismatch score `d <= 2G`, put

```
E0 = 2 G L p q
D  = 2 G p - (2 G - d) q.
```

For `k <= p`, the exact neighborhood optimum is
`E0 + min(0, L k (D - 2Gk))`. For `k >= p`, it is the global optimum `d L p q`.
An optimal update keeps the rows in place or moves all residues of `min(k,p)` smaller-class rows to the other block. The bound permits updates splitting residues across new columns.

For positive `k <= p`, improvement is possible exactly when `2Gk > D`. If `d = 2G` the starting alignment is optimal. If `G = 0` and `d < 0` a single transfer improves it. The score defines a metric when `G` and `d` are both positive.
With unit costs and balanced groups of size `N`, more than `N/2` coordinated rows
are needed. With mismatch cost 1 and any integer `G >= 1`, choosing `N = 2Gk+1`
gives a budget-`k` local optimum whose cost is exactly `2G` times the global
optimum, for every `L >= 1`.

## Scope

[Wang and Li](SOURCES.md) use COFFEE to evaluate EGMA moves. Here the input alignment is given, duplicate words are allowed and the sum-of-pairs objective charges terminal and internal gaps per column. The barrier concerns this scoring rule and starting family. It gives no guarantee for general EGMA moves, its progressive initializer or affine gap penalties.

See the [paper](docs/paper.pdf), [Lean statements](lean/palomar/RowBarrier/Challenge.lean), [verification details](VERIFICATION.md) and [local project paths](PALOMAR.md).

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

## Reproduce

```sh
python checks/solver.py 41 41 10 --gap 2 --mismatch 1 --length 5
python checks/verify.py
python checks/independent_singleton.py
python checks/independent_long.py
python lean/scripts/sync_interfaces.py --check
python checks/audit.py
python checks/package.py
python checks/audit.py --archive
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/RowBarrier/comparator.json
```

The example has initial cost 33,620 and global optimum 8,405. Budget 10 cannot improve it, whereas budget 11 can. The solver reports the first improving budget, or `null` if no move improves the initial score. Block positions are zero-based after dropping all-gap columns. The archive contains the source manifest and requires PyYAML and jsonschema for the audit.
