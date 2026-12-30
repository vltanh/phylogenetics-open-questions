# Non-transitive st-orientation is NP-complete at cubic girth six

Research draft for [docker2026.2](../../../questions/docker2026.2.json). The designated-source and designated-sink problem remains NP-complete for simple cubic graphs of girth at least six.

The construction replaces the middle rungs and one cross-edge of the two-ladder fork with copies of a two-port wire. The fork retains its boundary directions when the replaced edges are exempted from the local transitivity tests. The wire preserves the directed passages needed for retained-arc bypasses.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](SOURCE_AUDIT.md) and [credits](docs/CREDITS.md)
- [Graph constructor](checks/construct.py) and [executable certificate](checks/verify.py)
- [Lean proofs](lean/SquareFreeOrientation/Main.lean) and [Palomar metadata](lean/palomar/SquareFreeOrientation/formalization.yaml)
- [Standalone archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

## Verification

```sh
python3 checks/verify.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
(cd submission && sha256sum -c SHA256SUMS)
```

The executable checks the finite fork signature and the admissible wire and fork orientations, and tests the cubic and girth conditions of generated graphs. The constructor accepts a JSON instance with `variables`, `clauses`, and an optional satisfying `assignment`.

Lean verifies the central-input constraint, the explicit non-transitive fork orientation, the wire witness and its girth, and the directed wire passage with valid base graph labels. The finite Lean obstruction replays sufficient cycle, shortcut and degree constraints. The manuscript proves the contraction and extension arguments, global cubic girth, the positive NAE reduction and NP-completeness.
