# Verification record

The pinned build and local Lean axiom audit passed.

## Mathematical/source review

The author agent checked the unrestricted reduction, input normalization,
all-empty-row baseline, literal path semantics, distinct parent/child witnesses,
time assignment, fixed-threshold consequences and both solver modes. An
independent parent agent reviewed the literal DAG, run identities, feasibility
equivalence, source proof architecture, paper and solver interpretation.
It specifically checked that raw matrix optimum zero is handled by the
network baseline `max(1,...)`; every stated equivalence uses positive thresholds.

The canonical library contains 38 public theorems in four modules. The
independent Challenge repeats only definitions and theorem statements. The
Solution replays the actual proofs with its own copied inductive definitions;
it does not import or rely on Challenge holes. Exact replay and theorem-header
checks pass. No `sorry`, `admit`, or custom `axiom` declaration occurs in the
canonical library or Solution.

## Independent finite checks

`python checks/verify.py` passed:

| Check | Count |
| --- | ---: |
| Literal network instances | 372 |
| Complete leaf-order comparisons | 77,120 |
| Run/adjacency identities | 365,920 |
| Exact solver versus exhaustive minimization | 372 |
| MILP candidate versus exact optimum | 13 |

The graph checker computes actual descendant sets through independent
reachability; it checks unique root, all degree requirements, simple arcs,
temporal times, stack-freeness, connectivity and depth. It does not trust the
input matrix to supply the graph's clusters. Empty, singleton, repeated and
universal rows occur in the exhaustive two-row matrix tests on 2-4 taxa.
Seeded cases on 5-7 taxa are checked against every permutation.

The positive four-taxon fixture has optimum two. Numerical MILP outputs are
treated only as feasible upper bounds unless the exact search certifies
minimality. No numerical tolerance is used in the exact order/score checks.

## Packaging and visual review

- Official v0.4 metadata schema validation passes.
- Exact 38-target and definition synchronization passes.
- The five-page paper was rendered and checked.
- The deterministic submission ZIP, source-byte equality, member inventory,
  file manifest and archive hash were verified.
- Only this question directory is included in the proposed commit.

## Lean build and audit

`lake build` and `lake env lean scripts/Audit.lean` passed. The audit
checked 467 declarations loaded from the library and Solution. The
38 configured Solution statements also passed the target-by-target audit
with only `propext`, `Quot.sound`, and `Classical.choice` permitted.
Comparator, NanoDa, external Palomar submission, and independent human
review are pending.
