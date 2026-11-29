# Validation

Compilation and independent comparator verification are in progress. The paper
and README explicitly mark that status; this file records completed checks only.

- **Exact independent reproduction: passed.** `python3 checks/reproduce.py`
  computes all 40 pair/triple optima across both examples with an exact dynamic
  program. It checks the projection/metric values 17/18 and 13/13, the rational
  hypermetric certificate 40/3, its seven-cut primal decomposition, and attaining
  global alignments of scores 18 and 14. Arithmetic uses integers and `Fraction`.
- **Statement synchronization: passed.**
  `python3 lean/scripts/sync_challenge_defs.py --check` confirms that copied
  definitions and 15 Palomar theorem signatures match the library sources.
  Hypermetric witness identifiers are fully qualified to avoid namespace ambiguity.
- **PDF: passed.** `docs/paper.pdf` was built from the TeX source in two passes
  using pdfLaTeX. All eight pages were visually inspected; the final log contains
  no overfull boxes or undefined references. The PDF retains a pending-verification
  notice until the Lean and comparator checks succeed.
- **Lean library / Solution: pending.** Remote CI has compiled `Defs.lean` and
  reported actionable elaboration diagnostics in later modules; fixes are being
  applied. Local compilation was killed by the shared runtime memory limit.
- **Palomar comparator and axiom audit: pending.** No successful result is claimed
  before the complete library and Solution compile.
