# Local verification and package reproduction

The finite five-leaf result is partial relative to the original conjecture.
Lean 4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`
are pinned in `lean/`. The independent Challenge contains the 14 intentional
target holes. The substantive library and Solution pass the local kernel build
and axiom audit using only `propext`, `Quot.sound` and `Classical.choice`.

```sh
python3 checks/verify.py
python3 lean/scripts/check_source.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 checks/build_submission.py
python3 checks/build_submission.py --check
```

The mathematical scope and remaining formalization boundaries are in the
[readme](README.md). Comparator, NanoDa and external submission are pending.
