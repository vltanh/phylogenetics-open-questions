# Palomar verification/submission bundle

Project path: `huber2018.3-anchored-cycle-compatibility/lean`

Configuration: `palomar/AnchoredCycle/comparator.json`

Metadata: `palomar/AnchoredCycle/formalization.yaml`

Fourteen independent targets cover the concrete recursive frontier theorem,
single-cycle display equivalence and normal form, feasible and weighted
Betweenness equivalence, support-local closure obstruction, reduction of all
three rules to CL3 on cycle-only input, and the Fano incidence, incompatibility,
and exact optimum statements.

The Challenge imports Mathlib only and includes a verbatim copy of the shared
definitions. The Solution imports the proof library and repeats the same
statement headers. All definitions, hypotheses, and formal boundaries match
the manuscript's coverage table.

## Current state

- Mathematical and source review completed at draft level.
- Exact independent graph/order/solver checks passed.
- Static definition/header/admission checks and metadata validation supplied.
- Lean compilation, kernel acceptance, Comparator, and NanoDa: **not run**.
- External submission, registration, human endorsement: **not performed**.

When formal compilation is authorized in a later task:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/AnchoredCycle/comparator.json
```

Use the immutable published PR commit as the source. Record actual verification
reports before describing the bundle as kernel verified or accepted. The
current deliverable is a reviewed proof draft prepared for that workflow.
