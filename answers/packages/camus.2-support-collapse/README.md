# When gene tree edge collapse helps CAMUS network estimation

Collapsing gene tree edges below 75% can either restore or destroy exact softwired cluster recovery in CAMUS. Paired simulations with a fixed correct constraint, gene trees estimated from DNA and the same generating parameters exhibit both changes for every optimal tie choice. Calibrated quartet channels isolate a mechanism. At the same 68% retention and 85.6% estimation accuracy, the displayed pair passes the default filter for $x>596/621$ before collapse and for $x<17/42$ after collapse in a mixture indexed by $x\in[0,1]$.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Question](../../../questions/camus.2.json) · [Sources and reproduction](docs/SOURCES.md) · [Paired fits](checks/pairs.csv)

## Scope

The experiment measures changes in fitted network error under a fixed correct constraint using the default quartet filter and at most one added edge. It answers the exploratory accuracy question for simulated data. The examples do not establish a direction for the expected effect, a cutoff recommendation or accuracy on the avian data.

## Checks and proof map

Run `python3 -B checks/verify.py` for the exact probability table and `python3 -B checks/experiment.py` for the paired network fits. See [reproduction instructions](docs/SOURCES.md) for the full simulation. Run `python3 -B checks/package.py` with PyYAML to check interfaces and the [standalone archive](camus-collapse-palomar.zip) against its [checksum](camus-collapse-palomar.zip.sha256) and sources.

In `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The [Challenge](lean/palomar/CamusCollapse/Challenge.lean) contains comparison statements with proof placeholders. The [Solution](lean/palomar/CamusCollapse/Solution.lean) imports [Main](lean/CamusCollapse/Main.lean) independently. The audit checks the library and Solution. The [Comparator configuration](lean/palomar/CamusCollapse/comparator.json) specifies the targets. Run `python3 -B checks/comparator.py` from the package root with the pinned toolchain and Comparator installed to replay the comparison.

Lean proves the tie-aware filter criteria, contamination thresholds, retention odds, product-law risk bounds, pair success event and matched channel decisions across cutoffs. For the supplied candidate tables it checks the optimal scores, next lower scores and cluster losses. Tree interpretation, the coalescent derivation, multinomial evaluation, data simulation, software runs and generation of the candidate table are outside Lean.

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
| `defaultRecovery` | [Experiment](lean/CamusCollapse/Experiment.lean) | Section 4, strict pair success on counts |
| `selectedMass` | [Experiment](lean/CamusCollapse/Experiment.lean) | Theorem 4, cutoff including support equality |
| `extraErrors` | [Experiment](lean/CamusCollapse/Experiment.lean) | Section 5, cancellation of constraint clusters |
| `certificateSound` | [Experiment](lean/CamusCollapse/Experiment.lean) | Section 5, scores and errors over tied optima |
| `pairedWitnesses` | [Experiment](lean/CamusCollapse/Experiment.lean) | Section 5, [candidate gains and clades](lean/CamusCollapse/ExperimentData.lean) |
| `witnessOptima` | [Experiment](lean/CamusCollapse/Experiment.lean) | Section 5, loss for every maximizing candidate |
