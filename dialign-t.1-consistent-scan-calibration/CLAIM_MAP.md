# Paper / Lean fidelity map

All declarations below are in namespace `ConsistentScan`. The mathematical model uses finite types, rational probabilities and integer substitution scores. `Marginal.lean` proves the underlying finite-product identity over an arbitrary commutative semiring. No proof library file has an admission or custom axiom. The Lean files have been mathematically and source reviewed but **not compiled**.

## Numbered results

| Paper result | Exact Lean declarations | Scope correspondence |
|---|---|---|
| Proposition 1: exact compatible geometry | `gapCount_total`, `gapCount_ofGapCounts`, `rowPlacement_card`, `rowEmbedding_offset`, `rowEmbedding_consecutive`, `rowEmbedding_block_order`, `rowEmbedding_injective`, `placement_card`, `place_injective`, `fragment_placement`, `placed_order_iff`, `consistency_placed` | Nonnegative gap allocations include zero internal gaps. Positive block lengths make decoding injective. Fragment endpoints are literal finite row intervals. The same witness is order-preserving after placement. |
| Lemma 2: actual sequence-to-shape marginal | `marginal_injective`, `source_tail_marginal`, `fixed_input_tail` | Normalized independent physical sites are restricted along the proved injection. The score-law equality is derived; it is not an input assumption. The `placeInto` version transports different layouts to a common physical row-length vector. |
| Theorem 3: exact literal-fragment distribution | `consistency_edges`, `graphScore_columns`, `column_mass_partition`, `graphPGF_columns`, `source_score_is_graph`, `sourcePGF_columns`, `scorePGF_coeff`, `integer_tail_from_coefficients`, `source_score_shift`, `source_shifted_tail` | Actual deduplicated fragment edges lie within their witness columns. The label and edge fiber equivalences establish the factorization. Integer thresholds include negative shifted cutoffs. |
| Section 3 computation identities | `coefficient_convolution`, `bucket_elimination_step` | Exact polynomial convolution and factor elimination over any commutative semiring. The stated width-dependent operation count is the standard external elimination analysis, not a formal execution-cost theorem. |
| Theorem 4: first moment and clipped scan bound | `source_first_moment`, `source_scan_bound`, `source_scan_bound_clipped` | Exact `N q`, actual whole-sequence placement events, arbitrary dependence among placements, and the probability-one cap. |
| Lemma 5: discrete tail calibration | `tail_superuniform` | Arbitrary finite nonnegative rational masses; minimum attained score proves the result with ties. Normalization is unnecessary for this inequality. |
| Theorem 6: adaptive catalogue calibration | `eventMass_union_le`, `weighted_tail_union`, `adjusted_le_iff`, `placement_budget_sum`, `scan_catalogue_bound`, `clipped_rejection`, `calibrated_source_catalogue`, `sequence_mass_one` | The final theorem uses one `SequenceSite n` and one `sequenceMass n p` for every shape. Each shape's exact count and marginal law replace the generic candidate budget/tail. Explicit range is `0 ≤ alpha < 1`; normalization gives the endpoint one. |
| Proposition 7: literal source-to-Potts reduction | `singletonLayout`, `singletonFragment`, `singletonFragments`, `singletonConsistency`, `singleton_fragment_edges`, `singleton_source_score`, `singleton_full_sequence_tail`, `singleton_tail_count`, `powers_from_tail_counts`, `literal_source_potts` | Every graph comparison is an actual length-one fragment; a concrete single-column witness proves consistency. Uniform DNA tails are actual full-sequence tails, not abstract factors. The identity uses index `t=0,...,m−1`, threshold `t+1`, coefficient `2^t`, equivalent to the paper. |

## Definition-level correspondence

`Layout` records the number and positive lengths of ordered labeled blocks and the remaining row slack. `RowPlacement b slack = Sym (Fin (b+1)) slack` represents a nonnegative gap vector. `ofGapCounts` represents every such vector; `gapCount_ofGapCounts` recovers it exactly. `rowEmbedding` decodes the physical positions and contains proved range and injection obligations. `place` combines the rows, and `place_injective` proves that this is a count of distinct labeled placement functions.

`Fragment` stores distinct endpoint rows, their blocks, starting offsets, positive common length and interval bounds. `leftSite` and `rightSite` are actual residue sites. `fragment_placement` states their physical coordinates explicitly as block start plus fragment start plus offset.

`Consistency` is an explicit partial-alignment column witness: strict row order and equal columns for each fragment's matched sites. The formal theorem concerns this witness definition. The equivalence with the comparison-component/acyclic-succession characterization is cited source background; the Python implementation checks that characterization directly. No stronger simultaneous-alignment conclusion is hidden in an assumed probability contract.

`fragmentEdges` forms a finite set of ordered pairs and deduplicates overlaps. The paper and implementation use canonical row orientation before applying an asymmetric matrix. The formal algebra allows any fixed orientation and thus includes the paper convention. Reversing a fragment is not silently treated as identical unless its endpoints have first been canonicalized.

`sourceScore` sums primitive integer substitution scores. This is the proposed new statistic. It is not an assertion that DIALIGN's original sum of nonlinear fragment weights is unchanged. `sourceNatScore` supplies nonnegative polynomial exponents after a constant shift; the exact shift and tail equivalence are proved.

`ColumnSite` and `ColumnEdge` are fibers of the actual witness. `splitLabels` is an equivalence between all residue assignments and the independent tuple of column assignments. No equality-constraint-only or arbitrary unrealizable Potts model substitutes for the source geometry.

`Main.lean` fixes the actual row lengths `n`. Every candidate `Layout` supplies a proof that occupied length plus slack equals `n` in each row. `placeInto` therefore embeds into the same physical sequence space, and `fixed_input_tail` derives its null law. This is essential when applying one union bound across different shapes.

## External background and computational evidence

The formalized reduction ends with the finite identity

`sum_x 2^(monochromatic E x) = 4^n * (1 + sum_(t<m) 2^t * singletonTail E (t+1))`.

The standard relation `Z_G(4,1)=4^(c(G)) T_G(5,2)` and the Jaeger–Vertigan–Welsh classification are cited mathematical background. The package does **not** assert that complexity classes, polynomial reductions, the Tutte classification or elimination running time have been mechanized. The source-tail hardness conclusion uses a polynomial-time Turing reduction, not a single-query or parsimonious reduction. Its integer count form belongs to #P by direct assignment counting.

Isolated graph vertices are allowed in the mathematical layout as unused singleton sites and integrate independently. The executable canonical-block interface can instead omit them from the covered shape; probabilities are unchanged, and each removed physical letter contributes four to the partition function. The finite checks explicitly include isolated vertices.

The two bias examples and the reported finite check counts are executable evidence from `checks/verify.py`. They are not additional claimed universally quantified Lean results. The probability/PGF construction, finite union bound and generic variable elimination are credited background tools; novelty is claimed only for this source correspondence and combined objective/reduction.

## Independent Palomar model

`Challenge.lean` imports only Mathlib. The generator copies canonical definitions and the Geometry support lemmas required to construct `rowEmbedding`, plus `consistency_edges`, whose proof is an argument in the exact PGF statement. These are complete helper proofs, never admitted. The Comparator also lists all 41 substantive definitions and abbreviations. All 27 configured target bodies are omitted from the independent model and replaced by intentional placeholders in namespace `ConsistentScanChallenge`.

`Solution.lean` imports `ConsistentScan.Main` and provides the identical 27 statement headers. It does not import the Challenge. `scripts/sync_interfaces.py --check` compares definitions and headers against canonical sources. Registry `sorry_count=0` and `sorry_in_definitions=0` refer to the proof library and Solution; challenge placeholders are submission obligations, not proof admissions.

The source audit scans all proof modules and the Solution, validates metadata and detects interface drift. No compilation, kernel axiom audit, Comparator execution or NanoDa run is claimed. The supplied pinned project and audit script make those outstanding checks reproducible.
