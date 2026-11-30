# Verification record

Status: **source-reviewed Lean draft; no Lean compilation**. Exact mathematical computations and packaging checks were run. This file does not assert kernel certification or a successful external submission.

## Checks actually run

`python3 checks/verify.py` passes. It performs:

- Independent reconstruction of the literal binary timed graph and all 15 quartet laws using exact `Fraction` arithmetic.
- Enumeration of all eight displayed-tree switchings and strict anomaly inequalities for every absent displayed quartet.
- Independent reconstruction of the categorical NANUQ distance and graph cut edges.
- Reproduction of every deterministic ordering step, with equality to the saved complete transcript.
- Exact KKT inequalities, complementary slackness, residual and compatible positive bridge support.
- Verification of the supplied rational left inverse of the 15×15 split matrix. This supplies real uniqueness, in combination with the manuscript's identity.
- Exhaustion of all 60 circular orders for the Kalmanson obstruction.
- Exhaustion of 206 cached ordering states, yielding exactly the four stored orders, and verification of the exact KKT certificate for each.

`python3 checks/audit_sources.py` passes. It checks:

- Exact regeneration of independent definitions, 34 Challenge/Solution target interfaces, comparator and axiom-audit source.
- No `sorry`, `admit`, `axiom`, `native_decide`, `sorryAx`, unsafe declaration, opaque surrogate or constant in the solution library or wrappers.
- Exactly 34 intentional Challenge holes; no target proof imported by the Challenge.
- Matching metadata alignment and target manifest.
- Official `formalization.yaml` v0.4 schema validation.
- Pinned 40-character dependency commits and the correct project name.

The theorem source files have been reviewed for literal graph fidelity, independent hybrid routing, the first-pair interpretation, all ordering formulas, the complete nonnegative KKT condition (including zero-weight coordinates), uniqueness over the real field and the perturbation argument. `open scoped BigOperators` is explicit where used. Endpoint candidates are numerically sorted before tie breaking, matching the executable implementation.

The manuscript is built with two LaTeX passes and visually inspected from rendered pages. The `pdflatex` build is separate from Lean; no theorem compilation is implied.

## Reproduction

```sh
python3 checks/verify.py
python3 checks/audit_sources.py
python3 lean/scripts/sync_palomar.py --check
cd docs
pdflatex paper.tex
pdflatex paper.tex
```

The Python mathematics checks need only the standard library. Schema validation additionally needs `PyYAML` and `jsonschema`; LaTeX uses standard packages including TikZ. Numerical libraries used during discovery are not required to verify the result.

## Deferred checks

`lean/scripts/Audit.lean` contains the future `#print axioms` commands. The listed permitted standard axioms are an audit boundary, not an executed axiom report. Compilation, kernel acceptance, Comparator/NanoDa execution and Palomar submission remain unperformed. Large closed `decide` certificates may require further performance work when compilation is first attempted; their exact finite mathematical claims have been independently checked.
