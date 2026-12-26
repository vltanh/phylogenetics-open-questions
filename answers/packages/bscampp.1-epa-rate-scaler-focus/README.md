# A site-by-rate scaling error in EPA-ng fragment placement

EPA-ng v0.3.8 automatically switches to per-rate counters above 2,000 tips. A focused interval starting at site $b$ advances the counter pointer by $b$ instead of $bR$ for $R$ rates. For equal pendant lengths a bound from mismatched sibling pairs excludes the affected synthetic scores by over 1,200 log units. Correcting only this increment restores the singleton edge and score in an exhaustive synthetic example. In paired placements of 150-base fragments held out of the BSCAMPP example, mean delta error is $53/64$ under both builds at 2,000 tips. At 2,001 tips it falls from $162/64$ to $53/64$. At 5,000 tips it falls from $147/64$ to $34/64$.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Question](../../../questions/bscampp.1.json) · [Sources](RESEARCH.md)

## Scope

The paired comparison isolates a cause of increased placement error in a controlled deletion experiment. Attribution of the historical benchmark increase remains open because the original samples, fitted parameters and query batches are distinct.

## Checks and proof map

Run `python3 -B checks/verify.py` for the exact arithmetic, mismatch counts, [saved placements](checks/observations.json) and [paired errors](checks/heldout.json). The [experiment instructions](RESEARCH.md) describe the input pins and the [batch and singleton runs](checks/paired.py), [held-out fragments](checks/heldout.py) and [independent insertion check](checks/graft.py). Run `python3 -B checks/package.py` with PyYAML to check proof signatures and distribution contents. Run `python3 -B checks/comparator.py` after the Lake build for an independent kernel replay.

The [archive](submission.zip), its [checksum](submission.zip.sha256) and [manifest](MANIFEST.sha256) identify the reproducible package.

In `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The [Challenge](lean/palomar/EPARateScalerFocus/Challenge.lean) contains comparison statements with proof placeholders. The [Solution](lean/palomar/EPARateScalerFocus/Solution.lean) imports [Main](lean/EPARateScalerFocus/Main.lean) independently. The audit checks the library and Solution. The [Comparator configuration](lean/palomar/EPARateScalerFocus/comparator.json) specifies the targets.

Lean proves the offset identities, capped and uncapped score bounds, optimization guarantees and unknown-query transition identity. It bounds likelihoods for mixtures of conditional sibling products and excludes the reported scores given the bit and reading thresholds. It proves the missing-split increment for oriented side families and the placement loss bound under a score margin. Source interpretation, floating-point execution, fixture counts, tree restrictions and empirical comparisons are outside Lean.

[Defs](lean/EPARateScalerFocus/Defs.lean) uses integer counters. The capped comparison fixes the scaled contributions and omits an invariant component. Ranking requires bounds uniform in the parameters on each edge. It gives no guarantee that the numerical search attains an optimum.

| Theorem | Implementation | Manuscript |
| :--- | :--- | :--- |
| `scaler_index_relation` | [Layout](lean/EPARateScalerFocus/Layout.lean) | Proposition 1, address difference |
| `scaler_layout_agrees` | [Layout](lean/EPARateScalerFocus/Layout.lean) | Proposition 1, equality |
| `scaler_shift_round_trip` | [Layout](lean/EPARateScalerFocus/Layout.lean) | Section 2, signed displacement |
| `exact_compensation` | [Layout](lean/EPARateScalerFocus/Layout.lean) | Section 3, uncapped site compensation |
| `mixture_score_bounds` | [Layout](lean/EPARateScalerFocus/Layout.lean) | Section 3, ratio of uncapped mixtures |
| `strict_rank_stability` | [Layout](lean/EPARateScalerFocus/Layout.lean) | Proposition 3, symmetric score error |
| `effective_range` | [Capped](lean/EPARateScalerFocus/Capped.lean) | Section 3, capped counter errors |
| `capped_log_bounds` | [Capped](lean/EPARateScalerFocus/Capped.lean) | Section 3, capped counter errors |
| `capped_common_error` | [Capped](lean/EPARateScalerFocus/Capped.lean) | Section 3, capped counter errors |
| `optimized_bounds` | [Optimum](lean/EPARateScalerFocus/Optimum.lean) | Proposition 3, uniform error and suprema |
| `optimized_ranking` | [Optimum](lean/EPARateScalerFocus/Optimum.lean) | Proposition 3, edge ranking |
| `unknown_extension` | [Optimum](lean/EPARateScalerFocus/Optimum.lean) | Section 3, composition across an unknown query |
| `capped_total_bounds` | [Main](lean/EPARateScalerFocus/Main.lean) | Section 3, relative counters and weighted site scores |
| `relative_cap` | [Main](lean/EPARateScalerFocus/Main.lean) | Section 3, relative counters and weighted site scores |
| `heavy_pair_unique` | [Cherry](lean/EPARateScalerFocus/Cherry.lean) | Proposition 4, uniqueness above one eighth |
| `cherry_product_bound` | [Cherry](lean/EPARateScalerFocus/Cherry.lean) | Proposition 4, conditional mismatch product |
| `cherry_log_bound` | [Cherry](lean/EPARateScalerFocus/Cherry.lean) | Section 4.1, mixture bound and log sum |
| `synthetic_score_exclusion` | [Cherry](lean/EPARateScalerFocus/Cherry.lean) | Section 4.1, exclusion given the bit and score thresholds |
| `missing_split_increment` | [Delta](lean/EPARateScalerFocus/Delta.lean) | Proposition 5, exact missing-split increment |
| `placement_loss_bound` | [Delta](lean/EPARateScalerFocus/Delta.lean) | Section 5.1, change in loss against a fixed target |
| `placement_margin` | [Delta](lean/EPARateScalerFocus/Delta.lean) | Section 5.1, error radius under a score margin |
