# Palomar submission package

The targets cover the short-edge assertion of Conjecture 2.4 on finite
binary trees. The Yule critical ratio remains outside their scope.

| Input | Path |
| --- | --- |
| Draft manuscript | `docs/paper.tex`, `docs/paper.pdf` |
| Lean project | `lean/` |
| Pinned toolchain | `lean/lean-toolchain` |
| Dependency declaration and lock | `lean/lakefile.toml`, `lean/lake-manifest.json` |
| Challenge | `lean/palomar/ShortEdge/Challenge.lean` |
| Solution | `lean/palomar/ShortEdge/Solution.lean` |
| Comparator configuration | `lean/palomar/ShortEdge/comparator.json` |
| Official v0.4 metadata | `lean/palomar/ShortEdge/formalization.yaml` |
| Axiom audit | `lean/scripts/Audit.lean` |
| Source synchronization | `lean/scripts/sync_submission.py` |
| Exact independent checks | `checks/verify.py`, `checks/results.json` |

## Theorem correspondence

The targets cover conditional error transport, Fitch merge bounds, the
invariant region and its polynomial certificate, reconstruction accuracy,
the Poisson length bound and optimal first-order coefficients. The
uniform-tie reward is the reciprocal of the root set size when the true
state belongs to that set. A binary cherry witnesses sharpness for
arbitrarily small positive edge-change probabilities. The identification
of Fitch root states with minimum-change states is cited background.

## Reproduction

```sh
python3 checks/verify.py
python3 lean/scripts/sync_submission.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
```

## Scientific review boundary

The finite-tree short-edge assertion is the claimed mathematical contribution.
The Yule critical-ratio assertion is not resolved here, and high-birth Yule
consistency is credited to existing work. Publication priority requires
comparison with the inaccessible 2020 supplementary appendix, as documented
in `docs/SOURCE_REVIEW.md`. No independent human review or author endorsement
is claimed.
