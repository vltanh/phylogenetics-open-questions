# Validation

All formal verification gates passed on 29 November 2026 for source commit
`172b0b7353427e11a102755b0440ddfcbf6d51c5` in
[GitHub Actions run 46273349293, job 141378974803](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46273349293/job/141378974803).
Subsequent changes to this package update the manuscript and verification records;
the verified Lean proof sources are unchanged.

## Formal checks

- **Library and Solution compilation: passed.** `lake build` completed with the
  pinned Lean `v4.37.0-rc1` and Mathlib revision
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- **Axiom audit: passed for all 15 target declarations.**
  `lake env lean scripts/Audit.lean` reports only `propext`, `Classical.choice`
  and `Quot.sound`. The library and Solution have no `sorry`, added axioms or
  native-decision proofs. Closed finite certificates use `decide +kernel`, which
  checks the proof with Lean's kernel. The 15 intentional Challenge placeholders
  are not used by Solution.
- **Exact Palomar comparator: accepted.** Challenge and Solution exports agree
  on all target statements and their model definitions; dependency and axiom
  checks passed. No definition substitutions are permitted by the configuration.
- **Independent kernel checks: passed.** The comparator reports `success` for
  Lean default, nanoda and con-ron. The repository helper
  `.github/scripts/verify_alignment_comparator.sh` explicitly selects the two
  bundled independent kernels. Its Linux sandbox requires Bubblewrap and
  unprivileged user namespaces. The workflow records the setup.
- **Source synchronization: passed.**
  `python3 lean/scripts/sync_challenge_defs.py --check` confirms that the generated
  Challenge definitions and 15 theorem signatures are synchronized with their
  source modules. This generation check supplements the separate exact comparator.

The CI artifact `verification-kobayashi1998.2-metric-projection-bounds` contains
the axiom audit and comparator JSON report.

## Independent computation and manuscript

- **Exact reproduction: passed.** `python3 checks/reproduce.py` computes all 40
  pair/triple optima across both examples with an exact dynamic program. It checks
  the projection/metric values 17/18 and 13/13, the full hypermetric value 40/3,
  its seven-cut primal decomposition, and attaining global alignments of scores
  18 and 14. Arithmetic uses integers and Python `Fraction`. This is a separate
  check; the formal proofs do not trust the Python calculation.
- **PDF: passed.** The final manuscript was built from `docs/paper.tex` with two
  pdfLaTeX passes. All eight pages were rendered and visually inspected; the final
  log has no overfull boxes, underfull boxes, undefined references or warnings.
  Its verification statement records the successful formal checks above.

The general theorems apply to finite column lists, rational metric scores and
finite rational certificates. The exact examples define sequence alignments
directly as legal monotone lattice paths; no separately formalized equivalence
with the column-list `Aligns` predicate is asserted. The package proves stronger
bounds, their certificate consistency and two exact separations. It does not
claim an implemented LP solver, a general running-time improvement, affine-gap
coverage or closure of the original broad estimator question.
