# Verification record

Date: 29 November 2026.

## Native Lean

Lean 4.37.0-rc1 compiled all five library modules successfully:
`Defs`, `Moments`, `MatrixBound`, `LogDefs`, and `Main`.
The independent Palomar `Challenge` and `Solution` modules also compiled.
The Challenge emitted exactly its ten intentional placeholder warnings.
The library and Solution contain no proof placeholders or added axioms.

The audit imported Main and Solution and printed axioms for ten library results
and the corresponding ten submission results. All twenty use exactly
`propext`, `Classical.choice`, and `Quot.sound`; see [axiom-audit.txt](axiom-audit.txt).

`python3 lean/scripts/sync_challenge_defs.py --check` passed. It verifies that the
Challenge's local dependency closure contains only theorem-free definition modules,
that all ten theorem statements match the library and Solution, and that only the
Challenge has placeholders.

These native checks are separate from the independent sandboxed Comparator.
The enclosing PR's CI records Comparator execution, with fresh project builds
and a reused pinned dependency cache. This differs from the documented stronger
precondition of an entirely absent `.lake` directory; no project modules or Lake
configuration artifacts are reused. No local Comparator success is asserted here.

## Independent reference-code checks

`python3 checks/verify.py` passed:

- Five exact enumerated replicated laws, for n=1 through n=5.
- Exact second-moment identities and a strictly positive three-bit
  counterexample to replacing arbitrary replication by two-sister exchangeability.
- Three exact rational-screen regressions, including a case that passes the
  determinant inequality but fails a principal-minor certificate.
- 120 temporal one-triangle NMSC parameter choices, each with a mixture of three
  reversible four-state classes having different stationary distributions and
  substitution matrices.
- A finite positive-parameter near-boundary case with normalized sister coordinate
  0.4999708545925855.

The numerical code is unverified and does not formalize the NMSC sampling-consistency bridge.
