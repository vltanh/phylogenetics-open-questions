# Placing queries by joint spaced-word counts and distances

For [app-spam.1](../../../questions/app-spam.1.json), see the [paper](docs/paper.pdf) and [Lean statements](lean/SpacedBayes/Main.lean).

On a fixed tree, group labelled queries by their paired match counts and distance estimates across references. Smoothed edge frequencies give placement weights. Candidate-specific ranks give a prediction set with coverage at least $1-\delta$ within each group under query exchangeability. A supplied joint law gives posterior weights instead. In an independent seed example, combining the summaries gives Bayes error $13/64$ versus $1/4$ for either alone.

The theoretical method starts at the per-reference summaries on a fixed tree. It uses exchangeable labelled queries with fixed bins and offsets or a supplied joint model. Rank coverage is conditional on the group, with no guarantee for fixed training data or a fixed true edge. Biological performance and integration with a sequence collector remain untested.

## Labelled queries

Run `python3 src/joint_evidence.py --input checks/labelled.json`. In [the example](checks/labelled.json) the target matches the training rows for east. The weights are 7/8 and 1/8. The rank for west equals the error threshold 1/4, so the prediction set contains east alone.

Supply positive `offsets` keyed by every candidate edge. Each row of `training` has an `edge` and a `summary`. Each summary, including the unlabelled `query`, maps the same reference names to `[hits, distance]`. Use `[0, null]` for no hit and the string `"saturated"` for a saturated estimate with positive count. Numeric inputs can use JSON decimals or fraction strings. Counts and `count_width` are integers. Choose the partitions before inspecting the prediction sample.

The default `count_width` is 1, `distance_width` is 1/10 and `error` is 1/20. The count bin uses the ceiling of the quotient and the distance bin uses the floor. `weights` are smoothed frequencies. `p_values` are conformal ranks. `prediction_set` includes every edge with rank strictly above `error`. For an unseen group the weights follow the offsets and the set includes every edge.

## Supplied law

Run `python3 src/joint_evidence.py --input checks/example.json` for exact posterior probabilities. Each categorical outcome may encode the full joint summary across references. Distinct slots must be independent conditional on the edge. The example uses the seed model in the [paper](docs/paper.tex).

## Checks

```sh
python3 checks/verify.py
python3 checks/check_metadata.py
cd lean
python3 scripts/sync_targets.py --check
lake build
lake env lean scripts/Audit.lean
```

The metadata check uses PyYAML. See the [proof map](PROOF_MAP.md), [background](SOURCES.md) and [local verification](PALOMAR.md).
