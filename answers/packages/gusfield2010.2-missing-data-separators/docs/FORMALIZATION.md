# Formalization map

The [statement table](theorem-map.tsv) pairs labels in the [paper](paper.pdf) with [Challenge targets](../lean/palomar/MissingSeparators/Challenge.lean). The [route table](paper_routes.tsv) records the results cited inside their proofs. The [route checker](../checks/check_routes.py) compares these with dependencies derived from the Lean declarations. A label may group the construction, bounds and cases of one mathematical argument.

## Model

* [Base definitions](../lean/MissingSeparators/Defs.lean) specify optional Boolean entries, co-observation, walks avoiding deleted vertices and minimality under all proper subsets. The [star](../lean/MissingSeparators/Star.lean) is identified with Mathlib's star graph, and the leaves with the taxon rows.
* [General enumeration](../lean/MissingSeparators/BoundDefs.lean) accepts a partial matrix on finite types. State vertices lie in a product type. The witnesses of minimal separation must be observed. Unobserved vertices have no incident edges and cannot be necessary to separate observed endpoints. A block is an observed state of a column or a taxon missing there. The [enumeration](../lean/MissingSeparators/Blocks.lean) is a finite set of splits filtered by the component and legality tests.
* [Cover definitions](../lean/MissingSeparators/CoverDefs.lean) implement crossing and the parallel cover of same-character pairs in the binary model. A deleted endpoint cannot count as a separated pair. Each choice has a certificate of membership in an inclusion-minimal cover. The [crossing count](../lean/MissingSeparators/CrossCount.lean) counts ordered pairs of branch choices.
* [Growth](../lean/MissingSeparators/Growth.lean) applies the general enumeration to the explicit matrix. The output eventually exceeds any fixed integer multiple of a fixed power of `r+1`, and specifically any constant multiple of the complete-data bound for the literal matrix dimensions.

## Scope

The [paper](paper.pdf) supplies the implementation argument, word-model time and output costs, and the interpretation of Gusfield's MSPN criterion. The [tests](../checks/verify.py) use literal matrix graphs, deleted-set searches, the column algorithm and [Lean examples](../lean/scripts/RunMatrix.lean). Python execution is independent of the noncomputable finite-set specifications.

## Correspondence

| Paper label | Target | Proof module | Content |
|---|---|---|---|
| `lem:full` | `full_criterion` | [Full](../lean/MissingSeparators/Full.lean) | Two distinct full components characterize minimal separation of their representatives. |
| `lem:split` | `split_iff` | [Blocks](../lean/MissingSeparators/Blocks.lean) | Rows meeting one full component split exactly the separator. |
| `lem:split` | `encode_rows` | [Blocks](../lean/MissingSeparators/Blocks.lean) | Any untouched column encodes this row set by its states and individual missing taxa. |
| `lem:coverage` | `local_coverage` | [Blocks](../lean/MissingSeparators/Blocks.lean) | The chosen columns generate every minimal separator smaller than the column set. |
| `thm:enumerate` | `local_iff` | [Blocks](../lean/MissingSeparators/Blocks.lean) | Filtering gives exactly the requested small separators. |
| `thm:enumerate` | `enumeration_iff` | [Blocks](../lean/MissingSeparators/Blocks.lean) | Enumeration over all columns gives every requested separator. |
| `thm:bound` | `candidate_count` | [Blocks](../lean/MissingSeparators/Blocks.lean) | One column supplies at most one candidate per binary block assignment. |
| `thm:bound` | `local_count` | [Blocks](../lean/MissingSeparators/Blocks.lean) | For a size restriction the sum runs over the chosen columns. |
| `thm:bound` | `all_count` | [Blocks](../lean/MissingSeparators/Blocks.lean) | Summing the local counts bounds the full candidate list and its accepted subset. |
| `thm:bound` | `uniform_bound` | [Blocks](../lean/MissingSeparators/Blocks.lean) | A bound on missing entries in each column controls the total output. |
| `lem:matrix` | `column_card` | [Main](../lean/MissingSeparators/Main.lean) | Number of columns of the binary matrix. |
| `lem:matrix` | `row_card` | [Main](../lean/MissingSeparators/Main.lean) | Number of rows of the binary matrix. |
| `lem:matrix` | `both_states_observed` | [Main](../lean/MissingSeparators/Main.lean) | Both states occur in each column. |
| `lem:matrix` | `row_support_two` | [Main](../lean/MissingSeparators/Main.lean) | Each row observes precisely two columns. |
| `lem:matrix` | `matrix_injective` | [Extras](../lean/MissingSeparators/Extras.lean) | Different taxa have distinct partial rows. |
| `lem:graph` | `piAdj_iff` | [Main](../lean/MissingSeparators/Main.lean) | The observed co-occurrences give parallel paths with pendant vertices. |
| `lem:graph` | `piAdj_connected` | [Extras](../lean/MissingSeparators/Extras.lean) | The graph is connected when a branch is present. |
| `lem:star` | `convex_star_completion` | [Main](../lean/MissingSeparators/Main.lean) | Filling missing entries by zero gives connected state fibres. |
| `lem:star` | `star_model` | [Star](../lean/MissingSeparators/Star.lean) | The star is a tree and its leaves are exactly the taxon vertices. |
| `lem:hit` | `separation_iff` | [Main](../lean/MissingSeparators/Main.lean) | Separation of the zero endpoints is equivalent to hitting every branch. |
| `thm:paths` | `minimal_iff_choice` | [Main](../lean/MissingSeparators/Main.lean) | The minimal separators are exactly the branch choices. |
| `thm:paths` | `cut_injective` | [Main](../lean/MissingSeparators/Main.lean) | The separator determines the choices. |
| `thm:paths` | `separator_family_card` | [Main](../lean/MissingSeparators/Main.lean) | The branch selections give an exponential family. |
| `thm:paths` | `family_sound` | [Main](../lean/MissingSeparators/Main.lean) | Every member is legal and minimal. |
| `thm:paths` | `cutFin_card` | [Extras](../lean/MissingSeparators/Extras.lean) | Each choice has one vertex per branch. |
| `thm:mono` | `mono_cut` | [Monochrome](../lean/MissingSeparators/Monochrome.lean) | Each branch selection minimally separates the two source states. |
| `thm:mono` | `mono_iff` | [Monochrome](../lean/MissingSeparators/Monochrome.lean) | The target singleton is the only additional minimal separator of the source states. |
| `thm:mono` | `mono_family` | [Monochrome](../lean/MissingSeparators/Monochrome.lean) | The finite family consists exactly of the legal minimal separators of that pair. |
| `thm:mono` | `mono_small` | [Monochrome](../lean/MissingSeparators/Monochrome.lean) | These separators lie below the character cutoff. |
| `thm:mono` | `mono_size` | [Monochrome](../lean/MissingSeparators/Monochrome.lean) | The family with the singleton has size two to the number of branches plus one. |
| `thm:cover` | `cut_solution` | [Covers](../lean/MissingSeparators/Covers.lean) | Each choice extends to a parallel legal cover of all same-character pairs. |
| `thm:cover` | `cut_essential` | [Covers](../lean/MissingSeparators/Covers.lean) | Both members of the cover are necessary within it. |
| `thm:cover` | `solution_injective` | [Covers](../lean/MissingSeparators/Covers.lean) | Distinct choices give distinct inclusion-minimal covers. |
| `lem:cross` | `cross_iff` | [Crossing](../lean/MissingSeparators/Crossing.lean) | Two choices cross exactly when their bits differ in both directions. |
| `thm:count` | `cross_count` | [CrossCount](../lean/MissingSeparators/CrossCount.lean) | Exact count of ordered crossing pairs among the branch choices. |
| `lem:size` | `matrix_listed` | [Growth](../lean/MissingSeparators/Growth.lean) | The same-character separators occur in the general enumeration. |
| `lem:size` | `output_size` | [Growth](../lean/MissingSeparators/Growth.lean) | The full list has at least the size of the same-character family. |
| `lem:growth` | `powers_win` | [Growth](../lean/MissingSeparators/Growth.lean) | An explicit threshold makes a power of two exceed a fixed monomial. |
| `thm:obstruction` | `obstruction` | [Growth](../lean/MissingSeparators/Growth.lean) | Every fixed polynomial order in the branch count is exceeded eventually. |
| `thm:obstruction` | `no_complete_bound` | [Growth](../lean/MissingSeparators/Growth.lean) | The list exceeds every constant multiple of the complete-data bound. |
