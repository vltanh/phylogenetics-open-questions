# Verification record

Date: 29 November 2026 (America/Chicago). **No Lean compilation was run.** The proof assurance is
independent mathematical/source review plus the checks below. Neither these
checks nor the absence of source admissions establishes kernel correctness.

## Executed independent checks

`python3 checks/verify.py` passed. Its recorded output is
`checks/verification-results.json`.

| Check | Cases |
| --- | ---: |
| Literal gap-aware automaton words | 21,845 |
| Exhaustive two-row matrices | 4,369 |
| Random gapped/stratified matrices | 120 |
| Duplicate and boundary matrices | 5 |
| Directed graphs | 133 |
| Literal graph permutations | 1,929 |
| Single-row marginal comparisons | 330 |
| Exact conditional rank thresholds | 20 |
| Fixed-B rank thresholds | 13 |
| Scan and Monte Carlo configurations | 6 |
| Input validation cases | 4 |
| Dependence counterexample | 1 |
| Known-root stratification example | 1 |
| Explicit state-budget failure | 1 |

The test oracle enumerates labelled permutations independently of the grouped
algorithm and searches the literal degapped rows for HD. Graph checks compare
the encoded rows against separately enumerated directed Hamiltonian orders.
These bounded computations diagnose implementation and specification mistakes;
they are not a proof of the unrestricted theorems.

The two example programs return the exact values documented in the README:
`276/720 = 23/60` for the centered scan and `20/48 = 5/12` for the stratified
scan. The first uses 312 cumulative DP states and 618 transitions; the second
uses 80 cumulative states and 104 transitions. They are synthetic examples,
not biological benchmarks or performance extrapolations.

## Static and packaging checks

`python3 lean/scripts/sync_submission.py --check` compares all 27 interfaces,
independent copied definitions, proof wrappers, audit targets and Comparator
configuration. `python3 checks/static_audit.py` checks this synchronization,
proof-source admission/custom-axiom hygiene, public-module conventions, pinned
dependencies, theorem-map coverage and formalization.yaml v0.4 schema validity.
Its output is `checks/static-results.json`. Deliberate Challenge holes are
counted separately; none occur in the proof library or Solution.

The vendored schema is the v0.4 schema with identifier
<https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json>,
copied from the repository's previously audited specialized-alignment package.
The static checker uses PyYAML 6.0.3 and jsonschema 4.26.0 in this workspace;
compatible dependencies are listed in `checks/requirements.txt`. The solver
and mathematical checks otherwise use Python's standard library.

`python3 checks/package.py` builds a deterministic archive and per-file
manifest. `python3 checks/package.py --check` recreates the bytes in memory,
compares the archive, manifest and SHA-256 record, and checks ZIP integrity.
The archive hash is in `submission.sha256`; the manifest excludes itself and
the two archive-output files to avoid circular hashes. Bytecode, dependency
caches and LaTeX auxiliary files are excluded.

The final paper PDF has six pages, rendered from the supplied LaTeX source and
visually reviewed. Its SHA-256 is included in `manifest.json`.

## What has not been executed

- Lean parsing, elaboration or kernel checking.
- The provided `#print axioms` script.
- Comparator or NanoDa.
- Palomar submission or any external acceptance check.
- Human scientific review or biological power/adequacy evaluation.

The toolchain is `leanprover/lean4:v4.37.0-rc1`; the Mathlib source revision is
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The standard axiom list in the
Comparator configuration is an allowed set, not an executed dependency audit.
See `SUBMISSION.md` for optional next-stage checking commands and
`THEOREM_MAP.md` for precise formal coverage and external background.
