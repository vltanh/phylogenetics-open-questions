# Edit metrics that charge for the spacing of mutations

A draft gives a transformation metric with an information charge for the position of each mutation. An ordered pass admits arbitrary block lengths and unequal replacements with a single nondecreasing charge for the preceding copied run and a positive price per letter consumed or emitted. On a finite collection with finite, separating scores after symmetrization, the maximum triangle deficit gives the least nonnegative uniform initiation charge that makes the direct score a metric. All optimal passes between distinct words are preserved.

[Question](../../../questions/waterman1976.1.json) · [Waterman, Smith and Beyer](https://dornsife.usc.edu/msw/wp-content/uploads/sites/236/2023/09/msw-014.pdf) · [Source comparison](docs/sources.md) · [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex)

## Why location can affect the triangle inequality

Removing a mutation can concatenate the unchanged runs on either side. The longer run may cost more to specify at the next mutation. In the direct metric theorem either the combined charge is bounded by the separate charges or the canceled edits can pay for a deletion and an insertion that keep the runs apart.

For a block of consecutive edits the first column pays for the preceding copied run and the later columns pay zero location charge. A geometric waiting law gives an affine negative log cost and a quadratic prefix algorithm. The explicit codes use a free trailing run. The historical articles motivate the choice of what to charge. Their precise probability tables and boundary conventions are outside the construction.

## Reproduction

Run `python3 -B checks/verify.py` to compare the prefix algorithms with direct enumeration, verify activation of a block fee, test directed composition and check that a smaller initiation charge can leave a triangle violation.

From `lean/` run `lake build` followed by `lake env lean scripts/Audit.lean`. The audit checks the solution separately from the statement templates. The [comparator](lean/palomar/LocationMetric/comparator.json) lists the public theorems. The [standalone archive](palomar-source.zip) includes these sources, the manuscript and the independent checks. Run `python3 checks/package.py --check` from the package root to check the archive and its [checksum](palomar-source.zip.sha256).

## Proof map

Lean proves attainment and the metric properties for the single-letter and block scores, the block charge identity, the bound for copying unchanged blocks, geometric mixture inequalities, illustrative scores, the prefix recurrences for single-letter costs, the directed chain construction and the sharp triangle threshold for score tables. The paper supplies the parsing and code interpretations, runtime bounds, block recurrence, preservation of optimal scripts by a fixed charge and the unbounded-deficit example.

The [alignment definitions](lean/LocationMetric/Defs.lean) represent a gap by `none`. [Charges](lean/LocationMetric/Charges.lean) distinguishes the first edit from later ones. [Passes](lean/LocationMetric/Passes.lean) represents prescribed information costs, and [StartFee](lean/LocationMetric/StartFee.lean) defines a uniform initiation charge. The public names below belong to `LocationMetricChallenge`.

| Theorem | Implementation | Manuscript |
| :--- | :--- | :--- |
| `spacing_metric` | [Metric](lean/LocationMetric/Metric.lean) | Theorem 1, gluing and cancellation |
| `charged_metric` | [Metric](lean/LocationMetric/Metric.lean) | Theorem 1, gluing and cancellation |
| `geometric_spacing` | [Waiting](lean/LocationMetric/Waiting.lean) | Corollary 2, geometric mixtures |
| `location_example` | [Example](lean/LocationMetric/Example.lean) | Proposition 3, ordered costs |
| `edit_recurrence` | [DP](lean/LocationMetric/DP.lean) | Theorem 4, last edit and free tail |
| `terminal_recurrence` | [DP](lean/LocationMetric/DP.lean) | Theorem 4, last edit and free tail |
| `suffix_update` | [Suffix](lean/LocationMetric/Suffix.lean) | Theorem 4, affine updates |
| `affine_inner_minimum` | [Suffix](lean/LocationMetric/Suffix.lean) | Theorem 4, affine updates |
| `attain` | [Minimum](lean/LocationMetric/Minimum.lean) | Section 1, attainment |
| `letter_metric` | [Block](lean/LocationMetric/Block.lean) | Theorem 5, letter prices and block metric |
| `block_metric` | [Block](lean/LocationMetric/Block.lean) | Theorem 5, letter prices and block metric |
| `block_charge` | [Runs](lean/LocationMetric/Runs.lean) | Theorem 5, block pricing and copy condition |
| `block_preserved` | [Runs](lean/LocationMetric/Runs.lean) | Theorem 6, block metric fixed by composition |
| `copy_bound` | [Runs](lean/LocationMetric/Runs.lean) | Theorem 5, block pricing and copy condition |
| `affine_copy` | [Runs](lean/LocationMetric/Runs.lean) | Theorem 5, block pricing and copy condition |
| `directed_le` | [Closure](lean/LocationMetric/Closure.lean) | Theorem 6, directed chain infima |
| `directed_triangle` | [Closure](lean/LocationMetric/Closure.lean) | Theorem 6, directed chain infima |
| `greatest` | [Closure](lean/LocationMetric/Closure.lean) | Theorem 6, directed chain infima |
| `fixed` | [Closure](lean/LocationMetric/Closure.lean) | Theorem 6, directed chain infima |
| `preserves` | [Closure](lean/LocationMetric/Closure.lean) | Theorem 6, directed chain infima |
| `machine_metric` | [Closure](lean/LocationMetric/Closure.lean) | Theorem 6, directed chain infima |
| `startup` | [Threshold](lean/LocationMetric/Threshold.lean) | Theorem 7, sharp initiation charge |
| `sharp` | [Threshold](lean/LocationMetric/Threshold.lean) | Theorem 7, sharp initiation charge |
| `billed_max` | [Threshold](lean/LocationMetric/Threshold.lean) | Theorem 7, sharp initiation charge |
| `protected_scores` | [Core](lean/LocationMetric/Core.lean) | Theorem 6, preservation of direct metrics |
| `location_effect` | [Core](lean/LocationMetric/Core.lean) | Section 5, distinct costs under composition |
