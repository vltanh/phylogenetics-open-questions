# Verification

The executable computes the defined LCA order, searches for comparable pair labels, and checks the proposed obstruction by saturating closure and enumerating minimal generators. The tests compare the column basis rule on positive cases and check unequal-size or exchange-failure certificates on negative cases.

Lean verifies the same-closure transfer lemma, exchange for the column basis predicate, and a rooted inclusion order on singleton, pair and full-set vertices. The construction gives every label a defined LCA and distinct pairs have incomparable LCAs. The column identification and the comparable-pair obstruction proofs are in the manuscript.

```sh
python checks/verify.py
cd lean
lake build
lake env lean scripts/Audit.lean
```
