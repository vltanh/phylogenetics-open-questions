# Statement and proof map

[Manuscript](paper.pdf) · [TeX source](paper.tex) · [Comparator statements](../lean/palomar/BlobAmplification/Challenge.lean) · [Verification](../SUBMISSION.md)

## B-quartet inference

The [finite definitions](../lean/BlobAmplification/Defs.lean) use quartets as sets and tables of cherry pairs. Family membership marks a row as B. The other rows retain the fixed cherry table. This encodes the repeated inference step in [TINNiK](https://doi.org/10.1186/s13015-024-00266-2), after initial classification. The [choice procedure](../lean/BlobAmplification/RootDefs.lean) uses the matching condition within each row. It permits incompatible resolutions across rows. The ordered table gives the caterpillar example.

In the [two-group model](../lean/BlobAmplification/NoiseDefs.lean) the unresolved rows are all quartets except those meeting each group twice. The weights are products over independent errors on the resolved rows. The [branch model](../lean/BlobAmplification/BranchDefs.lean) uses equivalence of branch labels to group taxa at an endpoint of an edge. The graph interpretations in the manuscript explain how to obtain the table and the groups.

## Computation

The [scan](../lean/BlobAmplification/ScanDefs.lean) works with a finite family of blocks covering the active support. A probe tests one block for a given removed taxon. The [report count](../lean/BlobAmplification/TraceDefs.lean) takes a union across blocks for fixed input and output deletions. When the blocks form a partition it counts the set bits in all output masks. Arbitrary completed traces include FIFO execution. The separate finite scheduler searches a covering list of rows.

The [matrix procedure](../lean/BlobAmplification/MatrixDefs.lean) tests common neighbors. Its equivalence to positivity of a nonnegative integer product entry gives the link to fast multiplication. The Lean counts and correctness results are independent of the RAM implementation. The manuscript accounts for array preparation, queue maintenance and matrix arithmetic. The Python tests include direct comparisons with Lean execution.

## Declarations

The target names are in `BlobAmplificationChallenge`. The [machine-readable map](theorem-map.tsv) includes the fully qualified library and Comparator names.

| Paper label | Comparator theorem | Lean source | Interpretation |
| --- | --- | --- | --- |
| `lem:least` | `closure_closed` | [Closure](../lean/BlobAmplification/Closure.lean) | The universal closure satisfies every five-taxon rule. |
| `lem:least` | `closure_least` | [Closure](../lean/BlobAmplification/Closure.lean) | Every closed extension contains the closure. |
| `lem:least` | `closure_idempotent` | [Closure](../lean/BlobAmplification/Closure.lean) | Closing a family twice gives the same family. |
| `lem:envelope` | `stable_envelope_exists` | [Envelope](../lean/BlobAmplification/Envelope.lean) | Merging yields a stable cover with bounded total weight. |
| `lem:shell` | `stable_shell_closed` | [Closure](../lean/BlobAmplification/Closure.lean) | A rule cannot leave the union of terminal block quartets. |
| `lem:shell` | `amplification_superadd` | [Envelope](../lean/BlobAmplification/Envelope.lean) | The shifted binomial bound is superadditive. |
| `lem:shell` | `amplification_lt_succ` | [Envelope](../lean/BlobAmplification/Envelope.lean) | Its successive increments are positive. |
| `lem:shell` | `shell_card_bound` | [Envelope](../lean/BlobAmplification/Envelope.lean) | The total weight bounds the entire shell. |
| `thm:bound` | `closure_card_bound` | [Closure](../lean/BlobAmplification/Closure.lean) | The total seed count bounds the least closure. |
| `thm:bound` | `closure_card_universe_bound` | [Closure](../lean/BlobAmplification/Closure.lean) | All output quartets belong to the taxon universe. |
| `thm:bound` | `complete_collapse_requires_seeds` | [Closure](../lean/BlobAmplification/Closure.lean) | Complete collapse needs at least n minus three total seeds. |
| `thm:bound` | `support_locality` | [Closure](../lean/BlobAmplification/Closure.lean) | Only taxa in initial B rows can occur. |
| `thm:bound` | `activeTaxa_card_bound` | [Closure](../lean/BlobAmplification/Closure.lean) | Each initial quartet contributes at most four taxa. |
| `lem:valid` | `matching_splits` | [Validity](../lean/BlobAmplification/Validity.lean) | Every table of splits satisfies the partner restriction. |
| `lem:valid` | `matching_ordered` | [Validity](../lean/BlobAmplification/Validity.lean) | The ordered caterpillar table satisfies the partner restriction. |
| `lem:fan` | `fan_two` | [Sharp](../lean/BlobAmplification/Sharp.lean) | Two fan rows and a witness fill their five-set in one layer. |
| `lem:fan` | `fan_levels` | [Sharp](../lean/BlobAmplification/Sharp.lean) | A quartet with k outside taxa occurs by layer k minus one. |
| `lem:fan` | `fan_forces` | [Sharp](../lean/BlobAmplification/Sharp.lean) | A closed family containing a witnessed fan is complete. |
| `thm:fan` | `endpoint_separation` | [Sharp](../lean/BlobAmplification/Sharp.lean) | The endpoint quartet separates the two nonanchors. |
| `thm:fan` | `caterpillar_fan_full` | [Sharp](../lean/BlobAmplification/Sharp.lean) | The caterpillar fan forces complete collapse. |
| `thm:fan` | `caterpillar_minimum` | [Sharp](../lean/BlobAmplification/Sharp.lean) | Its seed count is minimal. |
| `thm:fan` | `output_bound_attained` | [Sharp](../lean/BlobAmplification/Sharp.lean) | Every positive seed count attains the shifted bound on a caterpillar. |
| `lem:pick` | `champion_mem` | [Selection](../lean/BlobAmplification/Selection.lean) | The selected taxon is among the candidates. |
| `lem:pick` | `champion_forces` | [Selection](../lean/BlobAmplification/Selection.lean) | A property propagating along the comparison arcs follows from its value at the selected taxon. |
| `lem:attach` | `one_step` | [Selection](../lean/BlobAmplification/Selection.lean) | One chosen seed joins a new taxon to a full family. |
| `lem:basis` | `basis_size` | [Basis](../lean/BlobAmplification/Basis.lean) | The construction uses at most one seed per additional taxon. |
| `lem:basis` | `basis_spec` | [Basis](../lean/BlobAmplification/Basis.lean) | The constructed rows contain the anchors and force the extended full family. |
| `thm:extra` | `extra_bound` | [Basis](../lean/BlobAmplification/Basis.lean) | A complete initial block only contributes its size minus three to the weight bound. |
| `thm:extra` | `need_extra` | [Basis](../lean/BlobAmplification/Basis.lean) | A given full block reduces the additional seed lower bound. |
| `thm:min` | `anchored_extension` | [Extremal](../lean/BlobAmplification/Extremal.lean) | The optimal extension can keep any prescribed pair of anchors. |
| `thm:min` | `extension_minimum` | [Extremal](../lean/BlobAmplification/Extremal.lean) | The fewest extra seeds equal the number of outside taxa. |
| `thm:min` | `minimum_for_table` | [Extremal](../lean/BlobAmplification/Extremal.lean) | The minimum applies to every table satisfying the partner restriction. |
| `thm:max` | `extension_growth` | [Extremal](../lean/BlobAmplification/Extremal.lean) | The maximum closure is exact for every feasible extra budget. |
| `thm:max` | `exact_growth` | [Extremal](../lean/BlobAmplification/Extremal.lean) | The sharp amplification formula holds on each fixed table satisfying the partner restriction. |
| `thm:one` | `one_false_seed_collapse` | [OneError](../lean/BlobAmplification/OneError.lean) | A single false two-plus-two quartet saturates the table. |
| `thm:one` | `missing_count` | [Errors](../lean/BlobAmplification/Errors.lean) | The resolved rows correspond to pairs from opposite sides. |
| `thm:one` | `false_output` | [Errors](../lean/BlobAmplification/Errors.lean) | False outputs include all of those rows, with exactly one initial error. |
| `thm:noise` | `polytomy_closed` | [Noise](../lean/BlobAmplification/Noise.lean) | The true unresolved rows are closed for the correct split table. |
| `thm:noise` | `collapse_iff` | [Noise](../lean/BlobAmplification/Noise.lean) | Under the correct resolutions collapse occurs exactly when an error occurs. |
| `thm:noise` | `mass_total` | [Noise](../lean/BlobAmplification/Noise.lean) | Independent inclusion probabilities define normalized weights. |
| `thm:noise` | `collapse_probability` | [Noise](../lean/BlobAmplification/Noise.lean) | The collapse probability allows different independent error rates. |
| `thm:noise` | `common_error_rate` | [Noise](../lean/BlobAmplification/Noise.lean) | A common error rate gives the power formula. |
| `thm:edge` | `card_bridgeRows` | [Bridge](../lean/BlobAmplification/Bridge.lean) | Crossing rows are counted by the product of eligible branch-pair counts. |
| `thm:edge` | `bridge_erasure` | [Bridge](../lean/BlobAmplification/Bridge.lean) | One crossing row in a closed family forces all crossing rows. |
| `thm:edge` | `bridge_loss` | [Bridge](../lean/BlobAmplification/Bridge.lean) | The crossing count bounds the output gain even with multiple samples per branch. |
| `lem:word` | `word_iff` | [Masks](../lean/BlobAmplification/Masks.lean) | Each bit of the packed result tests the exact rule and output condition. |
| `lem:scan` | `fresh_unseen` | [Masks](../lean/BlobAmplification/Masks.lean) | A scan reports only missing rows. |
| `lem:scan` | `fresh_sound` | [Masks](../lean/BlobAmplification/Masks.lean) | Every reported row is forced in any closed extension. |
| `lem:scan` | `advance_complete` | [Masks](../lean/BlobAmplification/Masks.lean) | The last processed premise covers the entire five-set. |
| `thm:trace` | `report_bound` | [Trace](../lean/BlobAmplification/Trace.lean) | Each report is charged to a new quartet with bounded multiplicity. |
| `thm:trace` | `trace_spec` | [Trace](../lean/BlobAmplification/Trace.lean) | Every legal completed trace gives the closure with exact probe count and bounded reports. |
| `thm:solve` | `solve_spec` | [Scanner](../lean/BlobAmplification/Scanner.lean) | The finite scheduler completes a scan of each output quartet. |
| `thm:solve` | `solve_bounds` | [Scanner](../lean/BlobAmplification/Scanner.lean) | The sharp output ceiling bounds block probes. |
| `thm:solve` | `sparse_scan_bound` | [Cost](../lean/BlobAmplification/Cost.lean) | Total seed count bounds scalar scans on a family of processed quartets. |
| `thm:solve` | `singleton_bound` | [Scanner](../lean/BlobAmplification/Scanner.lean) | The executable scan with singleton blocks satisfies the sparse bound. |
| `lem:round` | `round_closed` | [Product](../lean/BlobAmplification/Product.lean) | Fixed points of simultaneous inference are precisely closed families. |
| `lem:round` | `round_sandwich` | [Rounds](../lean/BlobAmplification/Rounds.lean) | Simultaneous rounds stay between the seeds and the closure. |
| `lem:round` | `finite_rounds` | [Rounds](../lean/BlobAmplification/Rounds.lean) | At most one round per new row suffices. |
| `lem:product` | `entry_positive` | [Product](../lean/BlobAmplification/Product.lean) | A positive integer product entry detects a common neighbor. |
| `lem:product` | `squareEntry_iff` | [Product](../lean/BlobAmplification/Product.lean) | The common neighbor is exactly a shared replacement taxon. |
| `thm:square` | `square_to_round` | [Product](../lean/BlobAmplification/Product.lean) | One product round only derives ordinary conclusions. |
| `thm:square` | `round_to_squares` | [Product](../lean/BlobAmplification/Product.lean) | Two product rounds include every ordinary conclusion under the partner restriction. |
| `thm:square` | `square_closed` | [Product](../lean/BlobAmplification/Product.lean) | A single product pass checks closedness. |
| `thm:square` | `iter_compare` | [Rounds](../lean/BlobAmplification/Rounds.lean) | A factor of two in product passes suffices for synchronous simulation. |
| `thm:square` | `square_rounds` | [Rounds](../lean/BlobAmplification/Rounds.lean) | Reaching closure in ordinary rounds bounds the required product rounds. |
| `cor:depth` | `fan_depth` | [Rounds](../lean/BlobAmplification/Rounds.lean) | A separated fan completes in at most three synchronous rounds. |
| `cor:depth` | `caterpillar_depth` | [Rounds](../lean/BlobAmplification/Rounds.lean) | The ordered caterpillar meets that depth bound. |
| `cor:depth` | `caterpillar_square_depth` | [Rounds](../lean/BlobAmplification/Rounds.lean) | The product implementation completes the caterpillar fan in at most six passes. |
