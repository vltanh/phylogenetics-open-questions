# When gene tree edge collapse helps CAMUS quartet filtering

On a fixed level-1 coalescent network, calibrated estimation channels at the same 68% retention and 85.6% accuracy give opposite effects under the 75% CAMUS cutoff. For mixture parameter $0\le x\le 1$, the displayed pair passes the default filter for $x>596/621$ before collapse and for $x<17/42$ after collapse. The draft gives sharp contamination criteria for arbitrary singleton laws and positive-margin pairs, a finite-sample guarantee accounting for unresolved families, and matched CAMUS experiments.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Question](../../../questions/camus.2.json) · [Sources](docs/SOURCES.md)

## Scope

Partial answer for the quartet filter with a fixed constraint tree. The matched synthetic inputs and exact recovery probabilities isolate selection on true genealogies. They leave open the effect on larger fitted networks, avian reconstructions and the choice of cutoff with empirical supports.

## Checks and proof map

Run `python3 -B checks/verify.py` to check the examples and exact probability table. See [reproduction instructions](docs/SOURCES.md) to run CAMUS on the synthetic inputs. The [standalone Lean archive](camus-collapse-palomar.zip) and [checksum](camus-collapse-palomar.zip.sha256) contain the sources used for local verification.

In `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The [Challenge](lean/palomar/CamusCollapse/Challenge.lean) contains comparison statements with proof placeholders. The [Solution](lean/palomar/CamusCollapse/Solution.lean) imports [Main](lean/CamusCollapse/Main.lean) independently. The audit checks the library and Solution. The [Comparator configuration](lean/palomar/CamusCollapse/comparator.json) specifies the targets.

Lean proves the filter tests for every tie order, the population thresholds, retention odds, the finite-sample bounds under an explicit product law, calibration and the matched channel transitions including the score comparison. It checks the maximum over a given path and the rational coalescent mixture. The graph interpretation, the derivation of the mixture from the coalescent, numerical probability table and external CAMUS execution are outside Lean.

[Defs](lean/CamusCollapse/Defs.lean) uses labels 0, 1 and 2 for the manuscript's labels 1, 2 and 3. An unresolved trial is `none`, with mass $1-\rho$. The risk sums the product masses of samples where at least one tie order fails. [Channels](lean/CamusCollapse/Channels.lean) gives the high-support masses, common miscall rule and score gain. `better` compares the weights of the same filtered set on the displayed sets of the constraint tree and its extension.

| Theorem | Implementation | Manuscript |
| :--- | :--- | :--- |
| `atomDist` | [Bounds](lean/CamusCollapse/Bounds.lean) | Theorem 1 and margins for Theorem 2 |
| `mixedLaw` | [Bounds](lean/CamusCollapse/Bounds.lean) | Theorem 1 and margins for Theorem 2 |
| `gapRange` | [Bounds](lean/CamusCollapse/Bounds.lean) | Theorem 1 and margins for Theorem 2 |
| `twoMargins` | [Bounds](lean/CamusCollapse/Bounds.lean) | Theorem 1 and margins for Theorem 2 |
| `oneMargins` | [Bounds](lean/CamusCollapse/Bounds.lean) | Theorem 1 and margins for Theorem 2 |
| `pair_iff` | [Order](lean/CamusCollapse/Order.lean) | Section 1, exact tests |
| `single_iff` | [Order](lean/CamusCollapse/Order.lean) | Section 1, exact tests |
| `uniformSingle` | [Threshold](lean/CamusCollapse/Threshold.lean) | Theorem 1 |
| `two_label_contamination` | [Threshold](lean/CamusCollapse/Threshold.lean) | Theorem 1 |
| `one_label_contamination` | [Threshold](lean/CamusCollapse/Threshold.lean) | Theorem 1 |
| `cutoff_retention_odds` | [Threshold](lean/CamusCollapse/Threshold.lean) | Section 2, retention odds |
| `oneTrial` | [Hoeffding](lean/CamusCollapse/Hoeffding.lean) | Theorem 2, conditional score |
| `jointLaw` | [Product](lean/CamusCollapse/Product.lean) | Theorem 2, independent trials |
| `sampleTail` | [Product](lean/CamusCollapse/Product.lean) | Theorem 2, independent trials |
| `gapTail` | [Risk](lean/CamusCollapse/Risk.lean) | Theorem 2, error bound |
| `pairRisk` | [Risk](lean/CamusCollapse/Risk.lean) | Theorem 2, error bound |
| `singleRisk` | [Risk](lean/CamusCollapse/Risk.lean) | Theorem 2, error bound |
| `survival` | [Phase](lean/CamusCollapse/Phase.lean) | Section 1, path maximum |
| `matchAccuracy` | [Phase](lean/CamusCollapse/Phase.lean) | Theorem 4 |
| `fullMass` | [Phase](lean/CamusCollapse/Phase.lean) | Theorem 4 |
| `visible` | [Phase](lean/CamusCollapse/Phase.lean) | Theorem 4 |
| `phase` | [Phase](lean/CamusCollapse/Phase.lean) | Theorem 4 |
| `comparison` | [Main](lean/CamusCollapse/Main.lean) | Section 1, comparison and scaling |
| `scaleInvariant` | [Main](lean/CamusCollapse/Main.lean) | Section 1, comparison and scaling |
| `validChannels` | [Main](lean/CamusCollapse/Main.lean) | Theorem 3, calibration |
| `opposite_calibrated_examples` | [Main](lean/CamusCollapse/Main.lean) | Theorem 3, mixture and opposite decisions |
