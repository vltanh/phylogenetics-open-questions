# Palomar handoff

**Question:** `inphynet.1`. **Full-question status:** Partial. **Scoped results:** Claimed.

Use the immutable commit SHA shown in the PR for branch
`research/inphynet1-cherry-obstruction-20261129` of
`https://github.com/vltanh/phylogenetics-open-questions`.

| Coordinate | Value |
| --- | --- |
| Project directory | `inphynet.1-cherry-test-obstruction/lean` |
| Challenge module | `CherryTests.Challenge` |
| Solution module | `CherryTests.Solution` |
| Comparator config | `palomar/CherryTests/comparator.json` |
| Metadata | `palomar/CherryTests/formalization.yaml` |
| Comparator targets | 27 |
| Lean toolchain | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib commit | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |

The Challenge imports only Mathlib and copies the complete shared definitions literally. Its 27 theorem headers match the proof library and Solution. The Solution imports the proof library and provides the corresponding proof terms. Intentional `sorry` placeholders occur only in the Challenge. No proof admissions or custom axioms occur in the library or Solution.

## Completed checks

```sh
python3 checks/verify.py
python3 lean/scripts/check_interfaces.py
```

Independent exact checks and all static interfaces pass. Metadata is validated against the official v0.4 schema. The paper and Lean have received independent mathematical/source review. These checks do not constitute Lean kernel verification.

## Pending gate before external submission

From the Lean project directory, obtain the pinned dependencies and run:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/CherryTests/comparator.json
```

Comparator is included in the pinned Lean version; its NanoDa/bubblewrap runtime dependencies must be available. Compilation, axiom inspection, Comparator and NanoDa have not been run. Resolve any elaboration/resource issues before representing the proof as kernel checked. No external Palomar submission has been made.

The metadata discloses AI assistance, the Partial full-question status, exact split-code and canonical small-tree formal scope, classical ingredients, and lack of human review. Full InPhyNet eligibility/postprocessing is source-audited rather than formalized; the Lean development proves the standard NJ counterexample and the constraint-block fact.
