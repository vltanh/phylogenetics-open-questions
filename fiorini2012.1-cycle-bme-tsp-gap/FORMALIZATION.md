# Exact theorem map and formal boundary

**Mathematical claim:** the original unrestricted cycle-metric limit is proved in the manuscript.

**Formal status:** source-reviewed Lean draft, not compiled. The formalization has 26 independent targets. They are not a claim of a completed formal proof from the literal graph definition of BME.

The independent Challenge copies `Defs.lean` verbatim and imports only Mathlib. The Solution repeats each Challenge signature verbatim and invokes a proved library declaration. `scripts/sync_interfaces.py --check` enforces this relationship and scans library/Solution sources for proof admissions and custom axioms. A successful source audit does not establish elaboration or kernel correctness.

## Numbered manuscript results

| Paper statement | Formal declarations | Exact scope and explicit premises |
|---|---|---|
| Theorem 1: incompatible-family bound | `three_branch_family_bound`; `pair_mass_quantitative` | The three rooted clade systems and their actual pair relations are supplied in cyclic order `(A,B)`, `(B,C)`, `(C,A)`. Their leaf counts sum to at most `n` (`hN`). Pairwise incompatible unions are hypotheses. The mass-cover inequality `hs` explicitly states that the total deficit is at most one displayed-split contribution plus the three relation sums. The graph-family classification and partition that establish `hs` are proved on paper, not in a literal graph datatype. |
| Theorem 2: finite cycle bound | `cycle_from_two_classes_remainder`; `cycle_from_two_classes`; `cycle_ratio_bound` | Requires the actual score lower decomposition `hscore`, bounds on the two class deficits, and the remainder bound `d₃ ≤ η`. Taking `η = 0` or `1` gives the parity-sensitive paper formula. The uniform target takes the remainder at most one. |
| Theorem 2: limiting ratio | `cycle_epsilon`; `cycle_ratio_tendsto` | Complete epsilon/limit argument for any real sequence satisfying the stated finite lower bounds and upper bound for all `n ≥ 3`. It does not assume its convergence conclusion. Applying it to the minimum over all graph trees uses the preceding paper-level bridges. |
| Lemma 3: disjoint boundaries/common vertex | `monochromatic_far_sides_compatible`; `common_boundary_vertex` | The former proves the set-theoretic incompatibility obstruction from the two monochromatic far sides. The latter derives pairwise intersection and the common vertex from explicit tree-separation and subtree-Helly hypotheses `hsep` and `hhelly`; pairwise boundary intersection is not assumed. Constructing those separation and Helly hypotheses from a literal tree is not implemented. |
| Lemma 4: reanchoring | `endpoint_union`; `reanchor_product`; `reanchor_low_cut` | The cut's endpoint/remaining-leaf partition, the published path cut formula, and the two endpoint masses are explicit inputs. Both the chosen side identity and the product deficit are proved, including zero endpoint depths. The conversion of graph path lengths to component-prefix depths remains the paper's argument. |
| Lemma 5: total clade mass and depth | `total_clade_mass`; `expected_depth_bound`; `total_clade_mass_bound`; `depth_pointwise`; `depth_times_mass_le_one` | Exact finite sums over clade systems. `CladeSystem` records leaf sets, the actual node clade sets, leaf depths, laminarity, Kraft equality, and ancestor counts. These are standard binary-tree representation properties, not the new depth or packing bound. |
| Lemma 6: two-component packing | `no_nested_pair_mass_bound`; `second_clades_disjoint`; `pair_mass_bound` | The general target has exactly the paper's no-nesting condition, `NoNestedUnions`. The specialization derives disjoint second-coordinate clades from pairwise incompatible unions and actual clade laminarity. No bound on the relation's mass is assumed. |
| Corollary 7: weighted split certificate | `weighted_deficit_bound`; `weighted_class_cut_bound`; `weighted_split_certificate` | The last target composes class bounds and nonnegative coefficients into the complete score inequality. The finite class decomposition and score linearity are explicit premises. |
| Lemma 8: semicircle decomposition/classes | No generic modulo/graph theorem exported | Proved in the manuscript by interval counting; independently checked on all relevant small cycles. This bridge is not represented as an already-proved formal target. |

## Background inputs, separated from the new argument

1. Chindelevitch–Penn–Bhatt, Theorems 2–3 and Appendix B: connected cut boundaries, the characterization of all cuts of weight below two, and their exact dyadic values.
2. Rooted binary trees have finite complete prefix-code representations, Kraft mass one, laminar descendant clades, and `depth + 1` ancestors per leaf.
3. A connecting edge separates disjoint connected subtrees; finite connected subtrees have the Helly property.
4. Pauplin's identity and the classical TSP/MST bounds provide the upper bound and objective normalization.

The manuscript supplies short mathematical arguments for the particular uses of these facts. None is declared as a custom Lean axiom. Where a graph fact is not implemented, it appears in a formal theorem as a visible structural premise, and the table above states that premise.

## Prepared checks

- `sync_interfaces.py --check`: literal definitions/signatures, generated Solution wrappers, and admission scan.
- `scripts/Audit.lean`: standard-axiom inspection commands for the library targets, prepared but not executed.
- Comparator: exact Challenge/Solution statements, permitted axioms `propext`, `Quot.sound`, `Classical.choice`, and NanoDa enabled. Prepared but not executed.
- `checks/verify.py`: exact independent structural checks, never cited as a proof for unbounded `n`.

The complete graph formalization is an outstanding verification task, despite the complete mathematical argument in the manuscript. It should be the next formalization task, before presenting this as a kernel-verified resolution.
