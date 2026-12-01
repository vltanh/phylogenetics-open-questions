# Palomar handoff

Question status: **Partial**. Verification: source-reviewed, uncompiled.

The package follows the reference directory's `docs/`, `checks/`, `lean/`, and
independent `lean/palomar/QuartetReplication/` organization.

- Project path: `lean` inside an isolated source snapshot.
- Metadata: `lean/formalization.yaml`.
- Comparator configuration: `lean/palomar/QuartetReplication/comparator.json`.
- Challenge and Solution: the two modules named in that configuration.
- Toolchain: Lean `v4.37.0-rc1`.
- Mathlib revision: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

Before external submission, compile the project, execute the axiom audit,
run Comparator/NanoDa in their supported sandbox, and inspect every theorem
against the paper. The source package is prepared for those checks; none has
been reported as completed. The continuous-time MSC application has partial
formal coverage as stated in the metadata and paper.

No external submission has been made. The review PR includes a `submission/` delivery wrapper with the immutable
source revision, archive, and SHA-256 manifests. The wrapper is outside the
sealed source snapshot, which contains only this question’s source files.
