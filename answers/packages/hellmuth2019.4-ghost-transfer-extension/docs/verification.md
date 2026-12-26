# Verification

The pinned library and Solution pass the Lean build and axiom audit. Local Comparator accepts the Solution against the Challenge with Lean, NanoDa and verified Con-Ron.

The library and Solution depend only on propositional extensionality, classical choice and quotient soundness. The Challenge and Solution share literal definitions. The source audit reconstructs the Challenge from the Solution by replacing just the selected theorem bodies. Comparator checks these theorems against the fixed definitions.

The graph checker computes vertex degrees and reachability in the network and its incidence subdivision. It tests support, distinct successors at speciation, transfer incomparability, contemporaneous donor and recipient positions, and the indegree excess. The [finite checks](../checks/verification.json) cover binary and nonbinary examples, including parallel arcs.

Run `python checks/audit_sources.py` to check the signatures, fixed definitions and project metadata. Run `python lean/scripts/build_submission.py --check` to compare the archive with the source files.
