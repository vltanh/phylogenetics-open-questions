# SparseMasn

The [root module](SparseMasn.lean) exposes the proofs. [Defs](SparseMasn/Defs.lean) specifies graphs, switchings and the sparse transcript. [Statements](SparseMasn/Statements.lean) gives the gall condition, state grammar, separators and compressed tables. [Agreement](SparseMasn/Agreement.lean) gives the subquadratic charge and tree theorem.

From this directory run the build and declaration audit.

```sh
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 -B scripts/sync_targets.py --check
python3 -B ../checks/comparator.py
```

The [toolchain](lean-toolchain) and [dependency revisions](lake-manifest.json) pin the proof environment. [Challenge](palomar/SparseMasn/Challenge.lean) contains the independent target statements. [Solution](palomar/SparseMasn/Solution.lean) discharges them by library theorems. [Comparator](palomar/SparseMasn/comparator.json) specifies the accepted axioms and target order.

See the [proof map](../docs/FORMALIZATION.md), [verification procedure](../docs/VERIFICATION.md) and [scope](../docs/REPORT.md).
