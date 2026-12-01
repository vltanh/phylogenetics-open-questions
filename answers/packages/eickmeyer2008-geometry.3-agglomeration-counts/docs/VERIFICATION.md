# Verification record and exact formal contract

## Status

**Partial** for catalogue question `eickmeyer2008-geometry.3`. **Claimed** for the NJ application and mathematical paper. The core numerical formulas are published results, explicitly credited. The Lean development is a **source-reviewed, uncompiled draft**. Neither a successful build nor kernel verification is asserted.

The coordinating agent reviewed the paper, the bridge and counting modules, the strict-metric construction, attribution, and the composed count theorem. A separate literal full-tree checker was written independently of the implementation. No human line-by-line review, source-author endorsement, external Palomar submission, or acceptance is claimed.

## Paper-to-Lean map

| Paper component | Draft declarations | Exact scope |
|---|---|---|
| Theorem 1: internal-tree pruning and shelling | `peel_iff_reverse_growth`, `peel_head_is_leaf`, `leaf_has_two_boughs` | `Peel` is a literal list of leaf-removal certificates. `Grow` is an independently recursive sequence of fresh-vertex attachments. Reversal equivalence and actual encoded degree-one deletion are proved; the degree-three-to-two-bough arithmetic is explicit. |
| Theorem 1: final-pair quotient | `terminalPairEquiv`, `terminal_pair_bijection`, `raw_card_twice_cone_card` | An explicit equivalence preserves a fixed symmetric edge set and sends an oriented terminal edge to its canonical orientation plus a Boolean. Thus every fibre has exactly two elements. |
| Theorem 2: root counts | `schedule_hook_formula`, `root_schedule_card`, `root_count_division`, `all_roots_count` | Counts are cardinalities of finite recursive shuffle types. The hook formula is proved by interleaving position counts and factorial identities, not assumed as a library axiom. |
| Theorem 2: actual cone half-sum | `fixed_topology_cone_count` | The theorem takes an explicit equivalence `RawTrace k E ≃ Σ r, RootSchedule (a r) (b r) (c r)`. It combines the actual cone quotient cardinality with the rooted hook formula to obtain the rational half-sum. This representation equivalence is a stated hypothesis. |
| Theorem 2: rerooting and terminal-edge counts | `reroot_identity`, `terminal_edge_identity` | Exact natural-number identities for the four branches around an internal edge, with no truncating division. They imply the displayed rational ratios. |
| Equation (3): extremal bound | `subcubic_degree_bound`, `subcubic_degree_bound_strict` | Algebra comparing `6^b 2^k` with `2^(k+2b)`. Gao–Peng's general graph degree-product inequality is cited, not formalized. The caterpillar equality case follows mathematically from its path example and this strictness. |
| Proposition 3: sampling | `shuffle_numerator`, `shuffle_uniform`, `root_mixture_uniform`, `terminal_quotient_uniform` | Actual binary interleaving words have the same exact rational probability; root-mixture and two-element-fibre mass identities are proved. There is no operational RNG semantics or probability-measure refinement theorem. |
| Proposition 4: witnesses | `lift_ab_slope`, `lift_share_slope`, `lift_disjoint_slope`, `lift_reduction`, `q_shift`, `lift_positive_gap`, `lift_unique_ab`, `four_pair_tie`, `lift_triangles` | Literal expanded `Q` row-sum algebra, quantitative strictness, permanent four-bough tie, and all new strict triangle inequalities. The backward iteration and open-region argument are given in the paper and checked finitely in Python. |

The external-graph-to-rooted-branch equivalence is explained and proved mathematically in the paper. It is **not constructed in Lean from an arbitrary `SimpleGraph`**. The theorem's explicit equivalence hypothesis must not be omitted when quoting the formal statement. Conversely, the finite-trace bridge and final-pair quotient are fully represented and proved in the draft; they are not imported as assumptions.

The 2020 geometric cone correspondence and general Gao–Peng degree-product inequality are published background. No local axiom restates them. No theorem formally connects every external graph to a Euclidean cone, proves the arbitrary-size Python program correct, proves the O(n) arithmetic bound, or formalizes spherical-volume sampling. The paper and metadata state these boundaries.

## Static source checks

`checks/source_audit.py` verifies:

1. The independent Challenge imports only Mathlib and contains a verbatim copy of `Defs.lean` definitions under the original namespace.
2. All 27 target signatures and local binder contexts match the Solution exactly and derive from the declared library sources.
3. The Solution imports the proof library, never the Challenge. Comparator target names equal the target manifest and metadata alignment entries.
4. The library and Solution contain no `sorry`, `admit`, `axiom`, `unsafe`, or `implemented_by` declarations/tokens outside comments. Only the 27 deliberate Challenge theorem placeholders remain.
5. The official v0.4 metadata schema validates, all target files exist, the toolchain and Mathlib revision are pinned, and no private scratch paths occur in delivered code.
6. The composed cone theorem retains its explicit root-decomposition equivalence. The README and manuscript retain their uncompiled/Partial statements.

These are source checks. They do not parse Lean completely, infer types, validate tactics, compute dependency axioms, or replace kernel verification. The prepared `lean/scripts/Audit.lean` checks all library declarations and all submitted Solution targets against the standard axiom allow-list after a future successful build. The Comparator records the configured axiom allow-list; actual dependency metadata is left unspecified until that audit runs.

## Exact finite mathematical checks

| Check | Scope | Outcome |
|---|---|---|
| Full-tree histories versus root hooks and implementation | Every labelled binary tree on 3–8 taxa: 11,464 trees | Passed |
| Aggregate cone totals | n=3,4,5,6,7,8 | 1, 3, 30, 450, 9,450, 264,600 |
| Final-pair quotient from literal cherry merges | All trees on 4–6 taxa: 483 cone fibres | Every fibre has exactly two raw orders |
| Sequential binary shuffle probabilities | Every word of total length at most 9: 1,023 words | Exact rational probabilities equal; each distribution sums to one |
| Strict-metric witness, literal `Q`, actual reduction | One seeded history for every labelled tree on 3–7 taxa: 1,069 trees | Strict triangles; unique chosen minimum above four boughs; exactly the two complementary minima at four |
| Invalid graph input and canonical seeded samples | Loops, duplicate edges, wrong degree, selected tree examples | Passed |

The independent checker constructs labelled trees by leaf insertion, recurses on literal full-tree cherry merges, and separately computes the hook expression. The witness checker computes literal row sums and performs actual NJ reduction rather than evaluating only the derived slope formulas. It shares the witness generator under test but independently checks its output conditions. All arithmetic is integer or `fractions.Fraction` arithmetic.

## Document and package checks

The LaTeX paper was compiled to PDF and every rendered page inspected. It has no clipped equations or overfull boxes; the final edition includes the explicit representation hypothesis and theorem map. The archive manifest records every bundled source/document checksum, and `checks/package.py` reopens the archive and verifies its contents.

## Not run

Lean elaboration/build, Lean kernel checking, the dependency audit inside Lean, Comparator, NanoDa, external Palomar submission, and human proof review. No check above substitutes for any of these.
