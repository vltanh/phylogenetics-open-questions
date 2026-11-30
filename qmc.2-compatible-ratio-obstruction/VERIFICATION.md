# Verification and correspondence

## Completed checks

- Independent mathematical review of the weighted certificate, representative-counting identity, equality rigidity, compatibility, thinness, activity, exact forced agreement and limiting recurrence.
- An independent literal graph checker enumerates all 64 oriented seed cuts and all 105 unrooted binary trees on six taxa; every tree retaining the unique bad split has score two, while the optimum is three.
- Six small expanded instances are exhaustively checked over their cuts, and twelve recurrence steps are checked with integers and exact fractions. Details: `checks/results.json`.
- Fifteen exact-matched Challenge/Solution targets and byte-identical canonical definition copies. The Challenge imports only Mathlib. Solution and proof sources contain no deliberate holes, custom axioms, unsafe declarations or native evaluation escapes.
- Metadata passes the official v0.4 schema. Local sources satisfy current module/public visibility and size rules, and all Git dependency revisions are pinned.
- The six-page paper PDF was rendered twice, checked for unresolved references and overflows, and visually inspected on all pages.

## Exact scope

The paper’s theorem map corresponds to the explicit finite split formulation in the Lean draft. `unique_ratio` quantifies over actual cuts of concrete taxon classes; `forced_agreement` applies to any pairwise-compatible split system retaining the target split; `every_order` assembles the all-n construction. The Pell targets prove the invariant, growth, quantitative error and arbitrary approximation to the limiting constant, and `pell_instances` links the recurrence to concrete admissible inputs.

The ordinary representation of tree edge splits and refinement of the concrete class-pair construction are mathematical interpretation facts, not a claimed formal graph-library equivalence. No execution trace for a particular randomized QMC implementation is encoded or claimed.

## Not executed

Lean/Lake compilation, kernel replay, the transitive axiom audit, Comparator and NanoDa. Static checks and finite experiments do not establish that Lean elaborates. The only intended proof holes occur in the independent Challenge. External Palomar submission and independent human specialist review remain pending.
