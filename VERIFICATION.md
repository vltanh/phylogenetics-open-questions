# Verification record

Research and source review: 29 November 2026. This record distinguishes exact executed checks from unexecuted formal verification.

## Executed and passed

| Check | Result |
|---|---|
| `python checks/verify.py` | PASS; exact standard-library rational arithmetic |
| Graph-derived quartet tables | All 130 internal-length/pendant-sum rows in the six-caterpillar, balanced-six, and seven-caterpillar tables agree with independent adjacency-graph edge cuts |
| Whole affine fibre | All 15 identities verified by their constant and linear coefficients, so the check is not restricted to sampled parameters |
| Fibre witnesses | Five exact rational interior parameters; both positivity endpoints; all 15 scores; nonproportionality through the fixed x and varying y coordinates |
| Fibre constraint matrix | Exact rank 7 on 9 edge coordinates; base length vector and stated perturbation vector lie in the kernel |
| Rigidity diagnostics | 64 rational positive instances each for balanced-six, seven-caterpillar, and matched-six configurations, plus equal-edge balanced-six/seven instances; observed ranks 8 and 10 as appropriate |
| `python checks/verify_geometry.py` | PASS; independent SymPy polynomial arithmetic from adjacency-graph distances |
| Seven-caterpillar geometry | All 70 I/P formulas, 90 restriction identities, 3 support maps, 3 kernel coefficient identities, and 2 attachment subtraction identities |
| `python lean/scripts/sync_challenge_defs.py --check` | PASS; 15 target signatures synchronized; Challenge definitions independent; Solution never imports Challenge |
| `python checks/check_submission.py` | PASS; formalization.yaml v0.4 schema, pinned manifest, license, target alignment, module headers and package limits |
| PDF production and inspection | Two-pass pdfLaTeX build; all seven pages rendered with Poppler and visually inspected; bibliography layout corrected; final LaTeX log has no layout warnings |
| `python checks/source_audit.py` | PASS; 12 proof modules; zero proof-library/Solution holes or custom axiom declarations;15 intentional Challenge target holes; every Lean module has the required module header |

The random positive instances are diagnostic checks. Universal rigidity is established by the mathematical derivations and represented by complete Lean proof source, not inferred from those tests.

## Source review

The originating research agent reviewed all derivations. A separate agent derived the seven-caterpillar deletion tables and suppressed-edge inversions independently, checked all 90 symmetry/restriction identities symbolically, and reviewed the balanced odd-cycle, matched-caterpillar, symmetry, and score arguments. The coordinating agent reviewed the principal finite-coordinate statements, mathematical scope, source provenance, and manuscript/Lean matching.

The second review made local proof-script robustness fixes by retaining an unrevised copy of equations used in more than one deduction and spelling out zero-product deductions. The coordinating review requested full attachment theorems with raw normalized-weight hypotheses; these are now in `Attachment.lean` and exposed as Palomar targets.

## Not executed

- Lean elaboration, compilation, or kernel checking.
- The commands in `lean/scripts/Audit.lean`.
- Comparator or NanoDa.
- A Palomar submission or external review.
- A human line-by-line mathematical review.

Consequently, `axioms: []` in metadata records the absence of custom axiom declarations in the supplied proof source; it is not the result of a kernel dependency audit. The Comparator configuration permits only standard `propext`, `Quot.sound`, and `Classical.choice`. Its permission list has not been validated by running the checker.

## Formal and provenance boundaries

Every numbered paper statement is represented at the same finite-coordinate scope. No arbitrary-tree coverage theorem is assumed. The proposed arbitrary-n extension is outside the manuscript's theorem claims and outside Lean scope, and its missing geometric steps are listed in `RESEARCH.md`.

The actual score formula is verified from primary TREE-QMC study code. That code's weights are empirical. The explicit metric normalization `2I/(P+2I)` is the mathematical subject of this draft; attribution of that normalization to the original Avni full text remains to be confirmed. See `SOURCES.md`.
