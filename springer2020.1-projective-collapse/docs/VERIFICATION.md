# Verification and correspondence

The manuscript's definitions of the root continuation, early-coalescence terms, and background terms match `Defs.lean`. Finite lineage histories are genuine rooted trees with a clade-based quartet decoder. `history_topology` exhausts 18 ranked histories. A correct-only early-event contribution is justified by these same tree histories, not an assumed score-gap inequality.

`Main.lean` proves exact background symmetry and score decomposition; positivity of exponential interval mass and an explicit positive-rectangle lower bound; strictness when the wrong score is finite; restriction compatibility; and the finite-score maximum statement. `Bounds.lean` supplies finiteness for bounded weights and combines the conditions into threshold and Poisson signal targets. The derived n-lineage/consistency discussion uses the explicitly listed standard background bridges outside the formal library.

All public theorem signatures are synchronized to the standalone Challenge and Solution, with byte-identical definitions in the Challenge. The Solution imports the proof library; the Challenge imports only Mathlib. All intentional proof holes are confined to the Challenge. The v0.4 metadata scope and alignment notes distinguish source-complete scripts from compiler/kernel acceptance.

The primary coordinating agent reviewed the coalescent history calculations, including the second root wait in balanced genealogies and candidate membership. A second agent source-checked Mathlib APIs against revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Its two definite API corrections were applied: the namespace `MeasureTheory.withDensity_apply`, and a dedicated `ENNReal.mul_pos_iff` helper in place of the globally ordered-semiring `mul_pos`. Deprecated `if_true`/`if_false` aliases were also replaced by explicit `if_pos`/`if_neg` reductions. The reviewer additionally checked the exponential/gamma measures, density positivity and measurability, interval lower-integral APIs, probability-measure bound, ENNReal finiteness/strictness lemmas, and finite-list exponential induction. Further review may find elaboration defects because the sources have not been compiled.

Independent check results are in `checks/results.json`: exact topology enumeration, exact rational whole-tree contraction probabilities, numerical root-tail/Laplace integrals, and threshold-history integrals for both rooted species shapes. These do not replace theorem proofs. The six-page manuscript was rendered with pdfLaTeX, inspected on every page, and has no remaining overfull-box or unresolved-reference warnings. The final source checker confirms 44 synchronized public targets, identical standalone definitions, no implementation or Solution admissions, and valid v0.4 metadata.

## Pending gates

Lean elaboration/build, kernel replay, runtime enforcing axiom audit, Comparator, NanoDa, specialist mathematical/novelty review, and Palomar submission.
