# Support overlap and small certificates for Minimum Genotype Removal

**Partial answer to [Gramm’s deletion question](../../../questions/gramm2003-consensus.34.json).** The [paper](docs/paper.pdf) gives a certificate bound in Theorem 5 and a deletion algorithm in Corollary 6.

Join distinct heterozygous supports that share at least two sites. For maximum component size h, every infeasible instance has an infeasible restriction to at most max(4,3h) rows. Branching on a minimal such restriction gives a constructive O(max(4,3h)^k poly(n,m)) algorithm for both ancestor conventions. This includes the four-row bound for pairwise intersections of size at most one. Tractability for deletion budget k alone remains open here.

## Finding a repair

Each row consists of calls 0, 1 or 2. A 2 denotes heterozygosity. The budget counts deleted row indices, including distinct copies of a repeated individual. Set `rooted=True` to include the zero ancestor. A prescribed ancestor can be normalized by flipping the homozygous bits at sites where its bit is one.

```python
from checks.repair import repair
rows = [(2, 2, 2), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
assert repair(rows, 0, rooted=False) is None
deleted, haplotypes = repair(rows, 1, rooted=False)
```

The [solver](checks/repair.py) returns zero-based indices and a dictionary of string pairs for surviving rows. `None` means the budget is insufficient. `repair` uses binary elimination and minimal conflicts. `overlap` computes h. `repair_plans` enumerates phase bits only for wide rows and has branching factor at most three for a prescribed ancestor or four for a free one.

## Verification

Lean proves the fixed-plan criterion, plan count, search equivalences, graph encoding, parity characterization and overlap theorem for every grouping that keeps shared site pairs together. The binary tree interpretation, odd-cycle application, polynomial cost analysis and Python implementation are outside the kernel proofs.

See the [source report](docs/REPORT.md), [manuscript](docs/paper.tex) and [Solution](lean/palomar/PhaseObstructions/Solution.lean). The [independent checks](checks/verify.py) require Python 3.10 or later.

```sh
python3 -B checks/verify.py --exhaustive
cd lean
lake build
lake env lean scripts/Audit.lean
```
