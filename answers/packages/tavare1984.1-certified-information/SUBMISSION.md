# Palomar submission handoff

**Status: Partial research result; complete uncompiled Lean proof-source draft.** The archive is ready for technical ingestion and subsequent validation. It has not been submitted to Palomar, accepted, compiled, or independently kernel checked.

## Layout

The directory follows `fischer2025-perfect.3-fixing-taxon-extremum`: `docs/`, `checks/`, a pinned `lean/` project, independent `lean/palomar/CertifiedInformation/Challenge.lean` and `Solution.lean`, strict Comparator configuration, `formalization.yaml`, and a source/axiom audit script.

The paper's named mathematical claims map to 21 principal Comparator targets; all supporting statements and definitions are also present in both standalone modules. Only Challenge proof placeholders are intentional. The canonical modules and Solution have no `sorry`, `admit`, custom axiom declaration, or `native_decide`.

## Pins

- Lean: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: `v4.37.0-rc1`, immutable manifest revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- Remaining dependency revisions: `lean/lake-manifest.json`, copied from the reference project.
- Metadata schema: official `formalization.yaml` v0.4, copied to `checks/formalization-v0.4.schema.json` for reproducible local validation.

## Checks already performed

1. Exact-rational independent Python verification, including literal labelled-lineage history enumeration, marginal geometric convolution, score bounds, finite tails, and the three-sample identity.
2. Mathematical source review of the finite moment induction, tail bound, and difference-of-information limit; literature/model boundary explicitly identified.
3. Canonical/Solution/Challenge source synchronization and statement/definition equality audit.
4. Metadata schema validation and archive membership/digest audit.
5. PDF rendering and visual inspection.

See `checks/verification.json`, `checks/package-audit.json`, and `checks/pdf-review.json` for executed status. None is a Lean kernel result.

## Reproduce source checks

From the question directory:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_palomar.py --check
python3 checks/audit_package.py
```

Metadata validation additionally requires PyYAML and jsonschema. The executable information calculator and independent mathematical tests otherwise require only Python's standard library.

## Deferred formal checks

Compilation was skipped, as permitted by the requested workflow. An eventual submitter should run the following with the pinned toolchain:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Then invoke a separately installed `leanprover/comparator` tool on `palomar/CertifiedInformation/comparator.json`, with its configured NanoDa check enabled. The configuration permits only `propext`, `Quot.sound`, and `Classical.choice`. These are the permitted set, not a reported actual dependency audit. Preserve the manifest pins during dependency setup. There is no claim that these deferred commands have succeeded.

## Fidelity boundary

The formal experiment is the explicitly defined finite first-event recurrence. Its standard continuous-time coalescent interpretation is credited to Griffiths–Tavaré (1996), equation (9); formal CTMC construction and probability normalization are outside this package. The derivative, marginal, score, moment, tail, interval, convergence, strict-witness, arithmetic-state, and rational-closure claims are proved in the draft sources from that recurrence. The known allele-information baseline is supplied from the Ewens law; arbitrary-baseline subtraction is formalized. Python correctness is independently checked, not proved by extraction.
