# Verification record

## Model interpretation

The [source audit](../SOURCE_AUDIT.md) locates the fixed-endpoint calculation and discusses the origin assumption. The effective transition, mismatch scale, stationary initialization and run product are specified in [SourceDefs](../lean/ThreeStateBlocks/SourceDefs.lean) and [Endpoint](../lean/ThreeStateBlocks/Endpoint.lean). The source inverse uses positive branch length, rate and extent. Both classes share one exit probability. The [tagged kernel](../lean/ThreeStateBlocks/OriginDefs.lean) chooses origin and class jointly at entry and keeps them until exit.

## Mathematical checks

* The rank bound factors through the middle state. It applies to any smaller row and kernel, including unnormalized weights. The rank-three result uses a nonzero stationary mass on every state and a nonsingular transition. The pair interpolation argument covers ties between the centre and a satellite by distinguishing conditional means.
* The word inverse uses moments of distinct observations. A zero covariance determinant on the separated family means that the centre equals the satellite average. The consecutive fourth moment then recovers the missing mode. The known-centre pivot applies at singular transitions too, provided the centre differs from both satellite means.
* The real square roots in the counterexample have exact squared values. Both witnesses have positive ordered modes and strictly ordered emission probabilities below the saturation limit. The ordered fork class contains distinct models with the same four-symbol law. A singular transition permits identical laws at every length.
* The unknown-calibration construction allows every entry fraction, including its endpoints. The feasibility interval assumes separate lower and upper bounds for each propensity. Its explicit interpolation attains every admissible point. The posterior comparison conditions on a known entry.

## Executable checks

[verify.py](verify.py) recomputes [results.json](results.json) with Python assertions enabled. The synthetic tests compare the forward sum against explicit paths, grouped runs, exact reduction at tied emissions and direct transition-first endpoint probabilities and finite prior likelihood ratios. A nonreversible chain exercises the general block rank claim. Round trips include negative first modes, tied centre means, a vanishing contrast and singular transitions. Inconsistent or unidentified tables exercise inverse failures.

For the radical example, substitute the weight expression linear in the radical using its known square. Each word probability becomes a polynomial in the radical of degree at most twice the length plus one. The test interpolates at distinct rational nodes and reduces the basis polynomials modulo the defining quadratic. It compares every entry of the four-symbol tables and checks distinct lag-four covariances. Real source transformations have a separate floating-point round trip.

The [proof map](../docs/FORMALIZATION.md) associates each statement with the relevant [paper](../docs/paper.pdf) label. The Lean declaration audit permits only `propext`, `Classical.choice` and `Quot.sound`. Intentional proof placeholders are confined to Challenge. Comparator replays the proof export with Lean, verified Con-Ron and NanoDa. The route check compares numbered references with proof-term dependencies. The executable checks provide independent diagnostics for the mathematical models. They do not prove code equivalence. See [local verification](../SUBMISSION.md) for commands.
