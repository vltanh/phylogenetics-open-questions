# Verification record

**Date:** 2026-11-29 (America/Chicago). **Research status:** Partial.

## Mathematical and source review

The manuscript and Lean draft were reviewed against the literal source
candidate algorithm: fixed exact medians of actual input-leaf subsets,
distinct occurrence identifiers, and the original tree objective.
`FORMAL_SCOPE.md` maps the numbered paper statements to their declarations and
records every external boundary. `INDEPENDENT_REVIEW.md` records the separate
mathematical and primary-source review.

The review checked the constructed finite sampling law, representative
distinctness, candidate membership, local median estimate, boundary-potential
induction, witness extraction, degree and depth consequences, and removal of
the auxiliary root on an original edge. The finite-leaf baseline
`2(1-1/k)` is credited to prior literature and is not a new formal theorem.

The independent Challenge/Solution interfaces have **12 target statements**.
Their source definitions and signatures are generated from the canonical
modules. Challenge placeholders are intentional. The canonical proofs and
Solution contain no intentional admissions or custom axioms.

**Lean was not compiled, elaborated, or kernel-checked.** The official Comparator,
NanoDa and executable axiom audit were not run. Static synchronization and
mathematical source review do not imply that Lean accepts the files. No human
peer review or external Palomar submission is claimed.

## Independent exact computations

`checks/verify.py` constructs finite shortest-path metrics, calculates exact
subset medians, enumerates the finite sampling construction, and compares
independent unrestricted and candidate tree dynamic programs. Its recorded
output is `checks/results.json`.

| Check | Completed cases |
| --- | ---: |
| Sampled labelings | 6,399 |
| Boundary potentials | 864 |
| Exact candidate/unrestricted dynamic programs | 216 |
| Finite-depth bounds | 189 |
| Root-position invariance | 224 |
| Candidate subsets | 7,908 |

The independent review checked the worked irregular-tree examples. The
12-leaf tree with internal degrees 5-6-5 has topology certificate 8/5 at budget
5 and 3/2 at budget 6; the credited finite-leaf baseline is 11/6. The paper
also retains an example where the topology certificate is weaker than that
baseline. Finite computations are supporting evidence, not an unrestricted
proof or an implementation refinement to Lean.

## Manuscript and package

LaTeX builds the six-page manuscript. All six rendered pages were visually
inspected, and the final build has no overfull boxes or undefined references.

`checks/package.py` validates the v0.4 metadata schema, ordered target list,
dependency pins, project identity, PDF and source replay. It builds a
deterministic archive with a SHA-256 manifest. `--check` verifies exact payload
bytes, source hashes and archive integrity; `submission.sha256` records the
archive checksum.

Reproduce the non-Lean checks with:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_interfaces.py --check
python3 checks/package.py --check
```
