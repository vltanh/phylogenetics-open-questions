# Verification

The offline Python checks compare quartet scores with unrooted tree scores, enumerate small QUBO ground states, check the penalty against infeasible bit vectors and compare nearest repairs against exhaustive tree families. The checks also recover rational flows as mixtures over feasible trees. ASTRAL v5.7.1 candidate scoring and exhaustive cluster search agree with an independent edge-split oracle on a profile with missing taxa and gene polytomies.

```sh
python -B checks/verify.py
python -B checks/build_archive.py
sha256sum -c palomar-source.sha256
```

Lean uses exact rational rule scores and finite cluster rows. The audit checks all project declarations imported by the Solution. The Comparator verifies the registered statements under the pinned toolchain and Mathlib revision.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/AstralQubo/comparator.json
```
