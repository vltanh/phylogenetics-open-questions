# Verification record

Date: 29 November 2026.

## Mathematical and source review

The coordinating agent independently checked the exact stationary joint transition table against Large–Holmes (2026), Sections A.2.2 and A.4.3. It reviewed the gap-state reversal, boundary factors, finite cut-mask expansion, row refill rule, empty/start/end cases, and the joint-versus-conditional distinction.

The proof source was reviewed without compiling. Pinned Mathlib APIs inspected include `List.bidirectionalRecOn`, `Fin.prod_ofFn`, `List.ofFn_comp'`, `List.ofFn_get`, `Fintype.prod_sum`, `Fintype.sum_bool`, `mul_left_cancel₀`, and the real-exponential comparison theorem. Source review also checked that the physical-rate identity is derived and that the main theorem does not assume its own probability or model-balance conclusion.

The independent target generator copies exact theorem signatures and fixed concrete definitions. Static checks reject admissions, custom axioms, `unsafe`, and `native_decide` from the proof library and Solution. The Challenge contains exactly one deliberate placeholder for each of its 25 targets.

## Executed finite checks

`python checks/verify.py` passed:

- **29,524** exact rational profile-weight and involution checks, all profiles through nine columns.
- **3,279** independent explicit sums over geometric fragmentations, all profiles through six columns at three continuation parameters, including zero.
- **37,449** exact emitted-alignment checks, all alignments through five columns over a two-letter alphabet with nonuniform stationary frequencies and a reversible substitution matrix. These check the actual algorithm, both complete row words, every homology coordinate, involution, profile transformation, and full joint probability.
- **48** physical-rate parameter cases, including zero time, checking the continuous-time formulas, nonnegative normalized joint rows, and representative path probabilities.
- The exact counterexample to plain row exchange: `P(ID)=1/108`, `P(DI)=1/432` at `λ=1, μ=2, t=log(2), r=1/2`.

The reference CLI also passed the supplied mixed-gap example and reported a successful involution check.

## Packaging and rendering

The package uses the official formalization v0.4 schema, a pinned Lean toolchain, and a complete pinned Lake manifest. Generation/synchronization, schema validation, no-admission source checks, and deterministic archive checks are run before delivery. The six-page PDF was built with two LaTeX passes, with no overfull-box warning, then rendered for visual review.

## Not executed

No Lean compilation or elaboration, kernel verification, compiled axiom audit, Comparator execution, human peer review, or external Palomar submission has been performed. `lean/scripts/Audit.lean` is supplied for a later compiled audit; it has not been run. Exact finite enumeration and source review do not imply compiler acceptance.
