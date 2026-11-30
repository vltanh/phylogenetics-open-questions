# Verification record

## What has been checked

- The original paper's Eq. (25) and open-question paragraph were read against the proposed objective. The uniform prior is retained as `ρ = 0`; total and per-site means are distinguished explicitly.
- The algebraic proof was reviewed independently by the coordinating agent and the research agent. The exact infinite-tail bound, all count cases, the joint mean-profile equality cases and the literal ancestral-history obstruction were checked.
- The draft paper was compared with all five Lean modules. `THEOREM_MAP.md` records the correspondence for every numbered result and the supporting recurrence and polynomial certificates.
- Mathlib source was inspected for the exponential, power-order, Hamming-distance, finite-sum, cancellation and order APIs used by the draft. Specific source issues found in this review were corrected. This does not establish elaboration success.
- The six-page PDF was built with two LaTeX passes and every rendered page was visually inspected. Tables, formulas and references are legible; no clipping or overfull boxes were observed.
- `checks/verify.py` passed all exact independent checks recorded in `checks/verification.json`: 36,093 literal-word probability comparisons, 8,748 count-vector rankings and 5,376 candidate ancestral words. The coordinating agent independently reproduced the literal-walk checks.
- `checks/source_audit.py` verifies the generated Palomar sources, all 21 shared definitions, all 27 target statement headers, no source admissions or custom axioms in the proof modules/Solution, pinned dependencies, and source file hashes. The deliberate 27 Challenge holes are excluded from proof-admission counts.
- `formalization.yaml` passed the official v0.4 JSON schema. `checks/metadata_validation.json` identifies that schema and records the validation result.
- The submission archive has a SHA-256 manifest and is checked after construction against every archived file.

## What these checks establish

The finite exact checks independently test the concrete JC walk interpretation and the central calculations. The full proof uses finite positive polynomial identities followed by a contraction theorem to cover every larger substitution count. It is not inferred from bounded enumeration.

The Challenge imports only Mathlib and independently repeats the data model. The Solution imports only Mathlib and contains the complete development under the Challenge namespace. There are no target hypotheses that assume the desired ranking or an unproved tail estimate. Source generation prevents a statement or definition from drifting between the two files.

## Pending checks

**No Lean compilation or kernel checking has been performed.** Complete proof source is present, but elaboration or tactic repairs may still be required. The user requested a verified draft without compilation; the verification delivered here consists of source review, statement matching and independent exact checks, not a claim of a certified formal theorem.

`lake build`, the `#print axioms` script, Comparator and NanoDa have not run. The permissible future axioms are only `propext`, `Quot.sound` and `Classical.choice`; no actual axiom report is claimed. Palomar has not received or accepted this package. No human or original-author endorsement is claimed.
