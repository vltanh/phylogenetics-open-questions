# Formalization map

The [statement table](theorem-map.tsv) pairs labels in the [paper](paper.pdf) with [Challenge targets](../lean/palomar/SparseBirooted/Challenge.lean). The [route table](paper_routes.tsv) records the results cited inside their proofs. The [route checker](../checks/check_routes.py) compares these with dependencies derived from the Lean declarations. A label may group the construction, bounds and cases of one mathematical argument.

## Model

* [Trees](../lean/SparseBirooted/Defs.lean) are rooted binary trees with ordered children. `Unique` requires disjoint children recursively. `Displays` requires the four labels and a clade separating the prescribed pairs. `Consistent` quantifies over trees whose leaf set is exactly the listed set.
* [Activity](../lean/SparseBirooted/CoreDefs.lean) requires distinct listed taxa and references, valid covered quartets on those taxa and use of every listed label. The proofs allow duplicate records with multiplicity. The decision problem and solver take a set of resolutions, with distinctness up to pair symmetry. The list-level `Nodup` targets concern syntactic equality. The paper explains why fresh labels and unordered pair enumeration preserve distinctness up to symmetry.
* [Reduction](../lean/SparseBirooted/Kernel.lean) retains the references and ordinary labels of frequency at least two. The reduced input can contain unused taxa. [Partial display](../lean/SparseBirooted/SearchDefs.lean) handles subsets with at most two, exactly three or all four labels present. [Tabulation](../lean/SparseBirooted/TableDefs.lean) builds feasible sets by size. The [cost](../lean/SparseBirooted/CostDefs.lean) counts candidate pairs of subsets including empty parts.
* [Balanced](../lean/SparseBirooted/BalanceDefs.lean), [dense](../lean/SparseBirooted/DenseDefs.lean), anchored and ambient expansions use disjoint sum types for fresh labels. Natural powers in the exported targets include exponent zero. The complexity consequences use a fixed positive exponent.
* [Ordering constraints](../lean/SparseBirooted/OrderDefs.lean) allow repeated literals within a clause. The conclusion uses distinct integer ranks on precisely the points in the emitted triples. Sorting those ranks gives a total order.

## Scope

The [paper](paper.pdf) explains root suppression, set semantics, certificates, storage, complexity consequences and ETH. The [source audit](SOURCE_AUDIT.md) identifies the published inputs. The Lean proofs cover the finite reductions, table invariants and counts. The [Python solver](../checks/solve.py) implements an indexed table and returns trees. The [independent tests](../checks/verify.py) compare path-based display and [Lean executions](../lean/scripts/RunQuartets.lean).

## Correspondence

| Paper label | Target | Proof module | Content |
|---|---|---|---|
| `lem:restrict` | `mem_erase` | [Trees](../lean/SparseBirooted/Trees.lean) | Erasing fresh labels preserves membership for each original label. |
| `lem:restrict` | `clade_erase` | [Trees](../lean/SparseBirooted/Trees.lean) | Erasing fresh labels preserves separation of the original labels. |
| `lem:restrict` | `unique_erase` | [Trees](../lean/SparseBirooted/Trees.lean) | Erasure retains uniqueness in the surviving tree. |
| `lem:restrict` | `displays_erase` | [Trees](../lean/SparseBirooted/Trees.lean) | A displayed quartet on original labels survives erasure. |
| `lem:restrict` | `displays_map_inl` | [Trees](../lean/SparseBirooted/Trees.lean) | Tagging leaves preserves and reflects display. |
| `lem:restrict` | `tag_equivalence` | [Expansion](../lean/SparseBirooted/Expansion.lean) | Tagging preserves and reflects consistency. |
| `lem:restrict` | `tag_active` | [Expansion](../lean/SparseBirooted/Expansion.lean) | Tagging preserves active coverage. |
| `lem:surgery` | `prune_mem` | [Prune](../lean/SparseBirooted/Prune.lean) | Pruning removes precisely the specified taxon. |
| `lem:surgery` | `prune_clade` | [Prune](../lean/SparseBirooted/Prune.lean) | Pruning preserves clades on the remaining taxa. |
| `lem:surgery` | `prune_unique` | [Prune](../lean/SparseBirooted/Prune.lean) | Suppressing unary vertices after pruning preserves uniqueness. |
| `lem:surgery` | `prune_display` | [Prune](../lean/SparseBirooted/Prune.lean) | Display survives pruning a label outside the quartet. |
| `lem:surgery` | `graft_mem` | [Prune](../lean/SparseBirooted/Prune.lean) | Grafting adds the new taxon at its mate. |
| `lem:surgery` | `graft_unique` | [Prune](../lean/SparseBirooted/Prune.lean) | Grafting a fresh label preserves uniqueness. |
| `lem:surgery` | `graft_display` | [Prune](../lean/SparseBirooted/Prune.lean) | Grafting a taxon outside a quartet preserves its display. |
| `lem:surgery` | `graft_pair` | [Prune](../lean/SparseBirooted/Prune.lean) | The new cherry separates its labels from any disjoint pair. |
| `lem:surgery` | `private_quartet` | [Prune](../lean/SparseBirooted/Prune.lean) | A quartet with a private taxon imposes no restriction on consistency. |
| `lem:surgery` | `unused_taxon` | [Prune](../lean/SparseBirooted/Prune.lean) | A fresh unused label can be added or removed. |
| `lem:surgery` | `ignore_unused` | [Kernel](../lean/SparseBirooted/Kernel.lean) | Filtering out unused labels preserves consistency if a label survives. |
| `lem:incidence` | `total_incidence` | [Incidence](../lean/SparseBirooted/Incidence.lean) | The sum of label frequencies equals four times the record count. |
| `lem:incidence` | `cover_incidence` | [Incidence](../lean/SparseBirooted/Incidence.lean) | Root frequencies sum to the record count plus the overlap. |
| `lem:incidence` | `ordinary_excess` | [Incidence](../lean/SparseBirooted/Incidence.lean) | Ordinary frequencies split into first uses and excess uses. |
| `lem:incidence` | `frequency_identity` | [Incidence](../lean/SparseBirooted/Incidence.lean) | Excess, overlap and imbalance decompose the slack exactly. |
| `lem:incidence` | `joint_bound` | [Incidence](../lean/SparseBirooted/Incidence.lean) | Joint frequency bounds the number of active taxa. |
| `thm:core` | `dropped_private` | [Kernel](../lean/SparseBirooted/Kernel.lean) | Each omitted quartet has an ordinary label used nowhere else. |
| `thm:core` | `core_records` | [Kernel](../lean/SparseBirooted/Kernel.lean) | Deleting all such quartets at once preserves consistency. |
| `thm:core` | `core_listed` | [Kernel](../lean/SparseBirooted/Kernel.lean) | Retained quartets use only retained taxa. |
| `thm:core` | `kernel_iff` | [Kernel](../lean/SparseBirooted/Kernel.lean) | The reduced instance is equivalent to the input. |
| `thm:core` | `kernel_taxa_bound` | [Incidence](../lean/SparseBirooted/Incidence.lean) | The reduced label count is at most excess plus two. |
| `thm:core` | `kernel_record_bound` | [Incidence](../lean/SparseBirooted/Incidence.lean) | The reduced record count is bounded by excess and overlap. |
| `thm:core` | `kernel_size` | [Incidence](../lean/SparseBirooted/Incidence.lean) | The slack bounds both reduced sizes. |
| `lem:split` | `partial_fork` | [Recurrence](../lean/SparseBirooted/Recurrence.lean) | Partial display at a fork is local to its children and the induced split. |
| `lem:split` | `partial_display` | [Recurrence](../lean/SparseBirooted/Recurrence.lean) | Partial display agrees with display when all quartet taxa occur. |
| `lem:split` | `split_recurrence` | [Recurrence](../lean/SparseBirooted/Recurrence.lean) | Feasibility is equivalent to the singleton or split test. |
| `lem:split` | `full_display` | [Recurrence](../lean/SparseBirooted/Recurrence.lean) | Full-set feasibility is equivalent to tree consistency. |
| `thm:table` | `search_correct` | [Recurrence](../lean/SparseBirooted/Recurrence.lean) | The recursive test detects feasibility at sufficient depth. |
| `thm:table` | `solve_iff` | [Recurrence](../lean/SparseBirooted/Recurrence.lean) | Recursive search on the reduced instance decides consistency. |
| `thm:table` | `table_entry` | [Tabulate](../lean/SparseBirooted/Tabulate.lean) | A table layer stores precisely the feasible subsets up to its size limit. |
| `thm:table` | `table_correct` | [Tabulate](../lean/SparseBirooted/Tabulate.lean) | The final membership test decides the input problem. |
| `thm:table` | `split_count` | [Cost](../lean/SparseBirooted/Cost.lean) | Ordered choices of subset and left part have total size three to the number of labels. |
| `thm:table` | `table_bounds` | [Tabulate](../lean/SparseBirooted/Tabulate.lean) | Excess limits table occupancy and the number of candidate splits. |
| `thm:table` | `kernel_work` | [Cost](../lean/SparseBirooted/Cost.lean) | Slack limits the number of candidate splits. |
| `thm:balanced` | `balanced_active` | [Expansion](../lean/SparseBirooted/Expansion.lean) | Balanced expansion preserves active coverage. |
| `thm:balanced` | `balanced_nodup` | [Expansion](../lean/SparseBirooted/Expansion.lean) | Balanced expansion preserves distinct records. |
| `thm:balanced` | `balanced_single` | [Expansion](../lean/SparseBirooted/Expansion.lean) | Balanced expansion preserves the one-reference condition. |
| `thm:balanced` | `balanced_equivalence` | [Expansion](../lean/SparseBirooted/Expansion.lean) | Balanced expansion preserves and reflects compatibility. |
| `thm:balanced` | `balance_size` | [Threshold](../lean/SparseBirooted/Threshold.lean) | Each round adds six taxa and two records. |
| `thm:balanced` | `balance_frequency` | [Threshold](../lean/SparseBirooted/Threshold.lean) | Each reference gains one occurrence per round. |
| `thm:balanced` | `balance_slack` | [Threshold](../lean/SparseBirooted/Threshold.lean) | Balanced expansion leaves the slack invariant. |
| `thm:balanced` | `balanced_power` | [Threshold](../lean/SparseBirooted/Threshold.lean) | A fixed power of the slack fits within the expanded taxon count at polynomial cost. |
| `thm:floor` | `joint_floor` | [Boundary](../lean/SparseBirooted/Boundary.lean) | Every active input at or below the one-sixth bound is consistent. |
| `thm:floor` | `incompatible_splits` | [Boundary](../lean/SparseBirooted/Boundary.lean) | Distinct resolutions of the same four taxa cannot coexist. |
| `thm:floor` | `beyond_floor` | [Boundary](../lean/SparseBirooted/Boundary.lean) | Inconsistent active instances occur one unit above the joint bound at unbounded sizes. |
| `thm:anchor` | `unique_padTree` | [Padding](../lean/SparseBirooted/Padding.lean) | Appending cherries preserves uniqueness. |
| `thm:anchor` | `display_old` | [Padding](../lean/SparseBirooted/Padding.lean) | The padded tree displays the tagged input quartets. |
| `thm:anchor` | `display_new` | [Padding](../lean/SparseBirooted/Padding.lean) | The padded tree displays each added quartet. |
| `thm:anchor` | `padding_iff` | [Padding](../lean/SparseBirooted/Padding.lean) | Cherry padding preserves and reflects consistency. |
| `thm:anchor` | `padInput_length` | [Quantities](../lean/SparseBirooted/Quantities.lean) | Each cherry contributes one record. |
| `thm:anchor` | `padTaxa_length` | [Quantities](../lean/SparseBirooted/Quantities.lean) | Each cherry contributes two taxa. |
| `thm:anchor` | `common_occurrences` | [Quantities](../lean/SparseBirooted/Quantities.lean) | The common reference gains one occurrence per cherry. |
| `thm:anchor` | `rare_occurrences` | [Quantities](../lean/SparseBirooted/Quantities.lean) | The frequency of the other reference is unchanged. |
| `thm:anchor` | `nodup_padTaxa` | [Quantities](../lean/SparseBirooted/Quantities.lean) | Padded taxon names remain distinct. |
| `thm:anchor` | `nodup_padInput` | [Quantities](../lean/SparseBirooted/Quantities.lean) | Padding preserves distinct records. |
| `thm:anchor` | `all_valid` | [Quantities](../lean/SparseBirooted/Quantities.lean) | Padding preserves quartet validity. |
| `thm:anchor` | `preserves_birooted` | [Quantities](../lean/SparseBirooted/Quantities.lean) | The reference pair still covers the records. |
| `thm:anchor` | `preserves_exactly_one_root` | [Quantities](../lean/SparseBirooted/Quantities.lean) | Each quartet retains exactly one reference under that hypothesis. |
| `thm:anchor` | `active_padding` | [Quantities](../lean/SparseBirooted/Quantities.lean) | Padding uses every taxon when the input does. |
| `thm:anchor` | `fresh_adjacent` | [Quantities](../lean/SparseBirooted/Quantities.lean) | Every fresh label co-occurs with the ordinary anchor. |
| `thm:anchor` | `connected_padding` | [Quantities](../lean/SparseBirooted/Quantities.lean) | Connectivity from the anchor survives padding. |
| `thm:anchor` | `polynomial_padding` | [Quantities](../lean/SparseBirooted/Quantities.lean) | Choosing the padding from the rare frequency enforces a power bound. |
| `thm:anchor` | `polynomial_size` | [Quantities](../lean/SparseBirooted/Quantities.lean) | The output lengths have polynomial upper bounds for fixed exponent. |
| `lem:block` | `ordinary_size` | [Block](../lean/SparseBirooted/Block.lean) | Removing the distinct references leaves the ordinary labels. |
| `lem:block` | `block_length` | [Block](../lean/SparseBirooted/Block.lean) | Each block contains one record per unordered ordinary pair. |
| `lem:block` | `block_member` | [Block](../lean/SparseBirooted/Block.lean) | Block records contain the prescribed pair and distinct listed partners. |
| `lem:block` | `block_nodup` | [Block](../lean/SparseBirooted/Block.lean) | Each block has distinct records. |
| `lem:block` | `block_pair` | [Block](../lean/SparseBirooted/Block.lean) | Every pair of distinct prior ordinary labels occurs in the block. |
| `lem:block` | `block_hits` | [Block](../lean/SparseBirooted/Block.lean) | Each prior ordinary label occurs with every other one. |
| `lem:block` | `augment_iff` | [Augment](../lean/SparseBirooted/Augment.lean) | A fresh block preserves and reflects consistency. |
| `lem:block` | `augment_complete` | [Augment](../lean/SparseBirooted/Augment.lean) | A fresh block makes ordinary co-occurrence complete. |
| `lem:block` | `augment_many` | [Augment](../lean/SparseBirooted/Augment.lean) | The block advances the uniform incidence bound by one round. |
| `thm:dense` | `dense_length` | [Dense](../lean/SparseBirooted/Dense.lean) | The dense expansion adds one label per round. |
| `thm:dense` | `dense_records` | [Dense](../lean/SparseBirooted/Dense.lean) | The number of block records is a difference of binomial coefficients. |
| `thm:dense` | `dense_active` | [Dense](../lean/SparseBirooted/Dense.lean) | Dense expansion preserves active coverage. |
| `thm:dense` | `dense_nodup` | [Dense](../lean/SparseBirooted/Dense.lean) | Dense expansion preserves distinct records. |
| `thm:dense` | `dense_single` | [Dense](../lean/SparseBirooted/Dense.lean) | Dense expansion preserves the one-reference condition. |
| `thm:dense` | `dense_iff` | [Dense](../lean/SparseBirooted/Dense.lean) | Consistency is equivalent before and after dense expansion. |
| `thm:dense` | `dense_rare` | [Dense](../lean/SparseBirooted/Dense.lean) | The rare reference keeps its input frequency. |
| `thm:dense` | `dense_complete` | [Dense](../lean/SparseBirooted/Dense.lean) | Any positive number of rounds makes the ordinary incidence graph complete. |
| `thm:dense` | `dense_many` | [Dense](../lean/SparseBirooted/Dense.lean) | Every ordinary label occurs at least as often as there are pairs of rounds. |
| `thm:dense` | `dense_quadratic` | [Dense](../lean/SparseBirooted/Dense.lean) | At least as many rounds as input labels give a quadratic frequency floor. |
| `thm:dense` | `dense_power` | [Dense](../lean/SparseBirooted/Dense.lean) | A fixed power bound on rare frequency coexists with quadratic ordinary frequency and complete incidence. |
| `thm:ambient` | `ambient_iff` | [Threshold](../lean/SparseBirooted/Threshold.lean) | Unobserved fresh taxa preserve consistency. |
| `thm:ambient` | `ambient_power` | [Threshold](../lean/SparseBirooted/Threshold.lean) | A fixed power of the larger reference frequency fits within the ambient label count. |
| `lem:orders` | `encode_size` | [Orders](../lean/SparseBirooted/Orders.lean) | The ordering constraints have linear length and distinct entries within each triple. |
| `lem:orders` | `rank_order` | [Orders](../lean/SparseBirooted/Orders.lean) | Ties between unrelated points can be broken without invalidating a strict triple. |
| `lem:orders` | `encode_sound` | [Orders](../lean/SparseBirooted/Orders.lean) | An ordering induces a satisfying assignment. |
| `lem:orders` | `encode_complete` | [Orders](../lean/SparseBirooted/Orders.lean) | A satisfying assignment provides integer coordinates. |
| `lem:orders` | `betweenness_iff` | [Orders](../lean/SparseBirooted/Orders.lean) | Satisfiability is equivalent to strict betweenness on all used points. |
