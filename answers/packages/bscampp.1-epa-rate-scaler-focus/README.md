# A site-by-rate scaling error in EPA-ng fragment placement

EPA-ng v0.3.8 automatically switches to per-rate counters above 2,000 tips. A focused interval starting at site $b$ advances the counter pointer by $b$ instead of $bR$ for $R$ rates. Correcting only this increment restores the singleton edge and score in an exhaustive synthetic example. In paired placements of 150-base fragments held out of the BSCAMPP example, mean delta error is $53/64$ under both builds at 2,000 tips. At 2,001 tips it falls from $162/64$ to $53/64$. At 5,000 tips it falls from $147/64$ to $34/64$.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Question](../../../questions/bscampp.1.json) · [Sources](RESEARCH.md)

## Scope

The paired comparison isolates a cause of increased placement error in a controlled deletion experiment. Attribution of the historical benchmark increase remains open because the original samples, fitted parameters and query batches are distinct.

## Checks and proof map

Run `python3 -B checks/verify.py` for the exact arithmetic, [saved placements](checks/observations.json) and [paired errors](checks/heldout.json). The [experiment instructions](RESEARCH.md) describe the input pins and the [batch and singleton runs](checks/paired.py), [held-out fragments](checks/heldout.py) and [independent insertion check](checks/graft.py). The [archive](submission.zip), its [checksum](submission.zip.sha256) and [manifest](MANIFEST.sha256) identify the reproducible package.

In `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The [Challenge](lean/palomar/EPARateScalerFocus/Challenge.lean) contains comparison statements with proof placeholders. The [Solution](lean/palomar/EPARateScalerFocus/Solution.lean) imports [Main](lean/EPARateScalerFocus/Main.lean) independently. The audit checks the library and Solution. The [Comparator configuration](lean/palomar/EPARateScalerFocus/comparator.json) specifies the targets.

Lean verifies the counter addresses, signed restoration in integer arithmetic, exact compensation, mixture inequality, cap and weighted log bounds, optimization and ranking guarantees and the unknown-query transition identity. The C++ execution path, machine arithmetic, tree restrictions, placements and delta errors are outside the formal model.

[Defs](lean/EPARateScalerFocus/Defs.lean) uses integer counters. The capped comparison fixes the scaled contributions and omits an invariant component. Ranking requires bounds uniform in the parameters on each edge. It gives no guarantee that the numerical search attains an optimum.

| Theorem | Implementation | Manuscript |
| :--- | :--- | :--- |
| `scaler_index_relation` | [Layout](lean/EPARateScalerFocus/Layout.lean) | Proposition 1, address difference |
| `scaler_layout_agrees` | [Layout](lean/EPARateScalerFocus/Layout.lean) | Proposition 1, equality |
| `scaler_shift_round_trip` | [Layout](lean/EPARateScalerFocus/Layout.lean) | Sections 2 and 3, address and score comparisons |
| `exact_compensation` | [Layout](lean/EPARateScalerFocus/Layout.lean) | Sections 2 and 3, address and score comparisons |
| `mixture_score_bounds` | [Layout](lean/EPARateScalerFocus/Layout.lean) | Sections 2 and 3, address and score comparisons |
| `strict_rank_stability` | [Layout](lean/EPARateScalerFocus/Layout.lean) | Sections 2 and 3, address and score comparisons |
| `effective_range` | [Capped](lean/EPARateScalerFocus/Capped.lean) | Section 3, capped counter errors |
| `capped_log_bounds` | [Capped](lean/EPARateScalerFocus/Capped.lean) | Section 3, capped counter errors |
| `capped_common_error` | [Capped](lean/EPARateScalerFocus/Capped.lean) | Section 3, capped counter errors |
| `optimized_bounds` | [Optimum](lean/EPARateScalerFocus/Optimum.lean) | Section 3, edge score suprema and unknown queries |
| `optimized_ranking` | [Optimum](lean/EPARateScalerFocus/Optimum.lean) | Proposition 3, edge ranking |
| `unknown_extension` | [Optimum](lean/EPARateScalerFocus/Optimum.lean) | Section 3, edge score suprema and unknown queries |
| `capped_total_bounds` | [Main](lean/EPARateScalerFocus/Main.lean) | Section 3, relative counters and weighted site scores |
| `relative_cap` | [Main](lean/EPARateScalerFocus/Main.lean) | Section 3, relative counters and weighted site scores |
