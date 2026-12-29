# Verification record

[Lean 4.37.0-rc1](../lean/lean-toolchain) and the [pinned dependencies](../lean/lake-manifest.json) compile the proof library and Solution. The [axiom audit](axiom-audit.txt) covers exported statements. The declaration audit covers all local library and Solution declarations. The exported statements pass Comparator with Lean, verified Con-Ron and NanoDa.

The [independent graph checks](../checks/verify.py) exclude candidates through budget three, replay the level-four return and recover the level-three optimum when the indicated collapse is omitted. The [pinned implementation](../checks/native_replay.py) agrees on budget three and returns level four. See [source conventions](REPORT.md), [formal scope](FORMALIZATION.md) and [commands](../VERIFICATION.md).
