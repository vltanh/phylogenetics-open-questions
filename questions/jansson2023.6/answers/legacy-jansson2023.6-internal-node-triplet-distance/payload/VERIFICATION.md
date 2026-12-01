# Verification record

The pinned Lean build passed on November 30, 2026. Comparator accepted all
19 original targets in both Lean and NanoDa. The dependency audit checked
188 library and Solution declarations and found only `propext`,
`Classical.choice` and `Quot.sound`.

## Exact executable checks

`checks/verify.py` passes for 1, 4, 26 and 236 rooted topologies on two, three,
four and five leaves, respectively: every ordered pair, 56,389 comparisons.
Its direct oracle builds ancestor chains and compares each three-label induced
topology; it does not use the optimized count formulas.

The same oracle and an independently derived three-matching implementation
agree on 350 random weighted pairs through 18 leaves. The 500 arbitrary matrix
checks concern only that secondary three-matching method. A 100,000-leaf star
confirms that leaf children do not enter the internal-pair loops. These checks
are implementation evidence, not a substitute for the general proof.

## Paper-to-Lean map

| Paper argument | Canonical declarations | Scope |
|---|---|---|
| Ordered distinct-pair moment | `pair2_ordered` | Literal finite-set weighted sum |
| Direct-parent compression | `sum_weighted_fibres`, `double_zeta_atoms`, `subtree_intersection_from_parents` | Arbitrary finite label/parent maps and ancestor predicates |
| Singleton elimination | `pair2_subset_singleton`, `singleton_cross_zero`, `gamma2_sparse`, `gamma2_subset_singleton` | Actual finite sets, arbitrary rational weights |
| Shared/mixed sparse counts | `pair2_sparse`, `mixed2_sparse`, `sparse_counting_transformation` | Separately defined dense and sparse formulas; only structural child-subset hypotheses |
| Global parametric expression | `shared_total_sparse`, `mixed_total_sparse`, `parametric_sparse` | Total finite sums with structural child-subset hypotheses |
| Internal-edge total and work | `internal_child_sum`, `loop_charge_product`, `internal_loop_charge`, `internal_loop_bound`, `all_three_passes_bound` | Concrete finite parent fibres and exact finite sums |

The Bansal--Dong--Fernandez-Baca LCA interpretation of the dense formulas is
cited background, as is standard postorder subtree aggregation. Neither is
asserted as a custom Lean axiom. The formal development does not claim to
extract or verify the Python parser, RAM instructions or string-label hashing.

## Package gates

The source auditor checks copied definitions, all selected theorem signatures,
complete canonical proof copies in the Solution, prohibited admissions/custom
axioms, pinned toolchain/Mathlib and Comparator target names. The Challenge's
intentional holes are excluded from the proof-hole prohibition.

The archive builder checks every member against `MANIFEST.sha256` and checks
byte-identical regeneration. The metadata is validated against the official
formalization.yaml v0.4 schema. PDFs are built twice and visually inspected.

## Independent review and final outcomes

A separate research agent reviewed every canonical Lean module and the paper.
It found no mathematical blocker in singleton elimination, disjoint mixed
counts, parent-cell reconstruction, the three work charges or integer bit
bounds. It inspected the relevant finite-sum, fibre-cardinality and singleton
APIs in the pinned Mathlib source. The review explicitly confirmed the
published tree/LCA interpretation remains background; this is not an
end-to-end formal verification of the executable.

The source and official v0.4 metadata audits pass for **19** matching Palomar
targets. Library and Solution contain zero source admissions and zero custom
axiom declarations; the Challenge has exactly 19 intentional holes. Both
standalone Palomar files import only Mathlib. The Solution repeats the
canonical proof bodies with the namespace changed.

The refreshed PDF was rebuilt with resolved references and inspected on
every page. The deterministic ZIP and all member hashes pass regeneration
and read-back checks. The exact checker counts appear in `checks/report.json`.
Human review, source-author endorsement and Palomar acceptance are not claimed.


## Reproducing the formal checks

Run from `lean/` with the pinned dependencies.

```sh
lake build
lake env lean scripts/Audit.lean
PATH="$(lean --print-prefix)/bin:$PATH" lake env lake comparator --config=palomar/TripletDistance/comparator.json
```

Integration repaired singleton-cancellation simplification and an unintended
recursive rewrite of the ordered-pair decomposition. The original target
statements and definition bodies were preserved. The audit command now
imports the built `TripletDistance.Main` module.
