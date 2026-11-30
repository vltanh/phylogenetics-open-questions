# Verification record

Status: **source-reviewed and experimentally checked draft; uncompiled Lean**. No external Palomar submission has been made.

## Mathematical and implementation checks

`python checks/verify.py --upstream /absolute/path/to/STRIDE` completed with:

| Check | Cases | Purpose |
|---|---:|---|
| Literal lossless histories | 2,748 | Every rooted unordered shape with 3–7 taxa, at most two duplications; checks detector soundness and zero true score. |
| Proper-clade support subsets | 52,112 | Exhaustively checks the necessary-and-sufficient unique-root certificate, independently of genealogy generation. |
| Isolated root-child witnesses | 33 | Checks full occupancy/topology acceptance and the resulting identifying calls. |
| Original STRIDE detector comparisons | 377 | Replays the unmodified upstream routine through an original in-memory tree adapter and compares exact counters. |

The source replay used upstream commit `4bc570b3a1efffe96215eab185ef89b4271c375c`. No upstream source is included in this package. `checks/verification-results.json` records the output. Running without `--upstream` repeats all independent checks and reports zero upstream comparisons.

The positive-loss numerical example uses `n=4`, `H=1`, `L=5`, `Λ=0.1`, and `b=0.05`. The sufficient loss radius is approximately `3.29346 × 10⁻⁶`; at half that radius, the computed expected-gap lower bound is approximately `0.016702`, strictly positive. This illustrates a nonempty bound, not a simulated or empirical consistency threshold.

The proof handles arbitrary finite lossless histories and arbitrary fixed finite species trees. These finite checks test the interpretation and expose implementation/case errors; they do not replace the uniform proofs.

## Proof-source and package checks

- Sixteen theorem headers match the independent Challenge and Solution exactly.
- Shared definitions are copied byte for byte from `Defs.lean` into the independent Challenge; the Challenge imports only Mathlib.
- Library and Solution contain no `sorry`, `admit`, or custom `axiom` declarations. Exactly sixteen intentional holes remain in the independent Challenge.
- Comparator targets and metadata alignment enumerate the same sixteen declarations.
- `formalization.yaml` validates against the official v0.4 schema, vendored unchanged from `mathlib-initiative/formalization.yaml` commit `99c678e569c7c4c0772db297c5ddd5e4c9b6322e`.
- The Lean toolchain, Mathlib tag and locked Mathlib revision match the Fischer reference layout: `v4.37.0-rc1`, revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- The archive contains the complete source package and a SHA-256 manifest. `checks/package.py --check` verifies file contents, archive paths, inventory, metadata and archive checksum.
- The PDF was built from the included LaTeX, rendered page by page, and visually inspected. No clipped content or overfull text was found in the final render.

## Review and limitations

The main agent reviewed structural proofs and the model application. A separate agent reviewed `Probability.lean` and the paper's positive-loss argument, checking the isolated birth-event probability, the Yule bound, count-weighted losses, the radius, and both probabilistic transfers. It requested explicit statement boundaries for Lemmas 7(b) and 8; the revised paper exposes the analytic hypotheses and leaves the Poisson identity in model-application prose. No substantive mathematical blocker was identified in this review.

Lean elaboration, kernel axiom checks, Comparator and NanoDa have **not** been executed. The supplied proof terms may still need elaboration fixes. The `#print axioms` audit is included for a future run, and metadata deliberately omits an unverified axiom inventory. The continuous-time GDL law and STRIDE implementation correspondence have the boundary recorded in `PROOF_MAP.md`. This package does not claim a complete solution of arbitrary-rate GDL consistency.
