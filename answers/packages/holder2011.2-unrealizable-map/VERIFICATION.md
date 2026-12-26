# Verification record

## What has been checked

- The original paper's Eq. (25) and open-question paragraph were read against the proposed objective. The uniform prior is retained as `ρ = 0`; total and per-site means are distinguished explicitly.
- The algebraic proof was reviewed independently by the coordinating agent and the research agent. The exact infinite-tail bound, all count cases, the joint mean-profile equality cases and the literal ancestral-history obstruction were checked.
- The draft paper was compared with all five Lean modules. `THEOREM_MAP.md` records the correspondence for every numbered result and the supporting recurrence and polynomial certificates.
- Mathlib source was inspected for the exponential, power-order, Hamming-distance, finite-sum, cancellation and order APIs used by the draft. The integration fixed proof elaboration issues while preserving all original theorem statements.
- The six-page PDF was built with two LaTeX passes and every rendered page was visually inspected. Tables, formulas and references are legible; no clipping or overfull boxes were observed.
- `checks/verify.py` passed all exact independent checks recorded in `checks/verification.json`: 36,093 literal-word probability comparisons, 8,748 count-vector rankings and 5,376 candidate ancestral words. The coordinating agent independently reproduced the literal-walk checks.
- `checks/source_audit.py` verifies the generated Palomar sources, all 21 shared definitions, all 27 target statement headers, no source admissions or custom axioms in the proof modules/Solution, pinned dependencies, and source file hashes. The deliberate 27 Challenge holes are excluded from proof-admission counts.
- `formalization.yaml` passed the official v0.4 JSON schema. `checks/metadata_validation.json` identifies that schema and records the validation result.
- The submission archive has a SHA-256 manifest and is checked after construction against every archived file.

## What these checks establish

The finite exact checks independently test the concrete JC walk interpretation and the central calculations. The full proof uses finite positive polynomial identities followed by a contraction theorem to cover every larger substitution count. It is not inferred from bounded enumeration.

The Challenge imports only Mathlib and independently repeats the data model. The Solution imports only Mathlib and contains the complete development under the Challenge namespace. There are no target hypotheses that assume the desired ranking or an unproved tail estimate. Source generation prevents a statement or definition from drifting between the two files.

## Pinned Lean verification

The project built with Lean `v4.37.0-rc1` and the pinned Mathlib revision. Comparator accepted all 27 original targets in both Lean and NanoDa. The enforcing audit in `lean/scripts/Audit.lean` checked 687 declarations from the five library modules and independent Solution. Their dependencies are limited to `propext`, `Quot.sound` and `Classical.choice`.

The integration expanded ambiguous inline tactic blocks, supplied explicit cast and positivity witnesses, and removed tactic steps whose goals were already closed. The original shared definitions and all target statements were preserved.

The source question asks whether a maximizing count and mean configuration can be unrealizable. The three-taxon construction answers that existence question for the original uniform-prior model. Its extensions to a common exponential prior and the exact feasible-score loss are additional claims of this package.
