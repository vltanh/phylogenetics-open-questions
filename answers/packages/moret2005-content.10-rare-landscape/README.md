# The low-rate parsimony and profile likelihood landscape on genome states

A partial answer to [moret2005-content.10](../../../questions/moret2005-content.10.json) treats finite abstract state spaces with a common stationary distribution and generating branch times proportional to a small parameter. The candidate uses a fixed irreducible reversible generator with arbitrary nonnegative fitted times. Its jump graph may omit true moves.

For every fixed candidate, metric parsimony has a leading penalty determined by cut costs of the true splits. The population profile likelihood uses that penalty for the fitted jump distance, followed by an optimization over shortest-history polynomials. A near-optimal fit has asymptotic total length determined by its leading cost and mean exit rate. The nearest-neighbor interchanges at one true edge agree through the order of the generating scale. Their fitted central edges have smaller order. The choice of true edge scales can reverse comparisons between interchanges at different edges.

The [paper](docs/paper.pdf), [TeX](docs/paper.tex), [source review](RESEARCH.md) and [proof map](docs/FORMALIZATION.md) give the assumptions and proofs. Arbitrary generating branch lengths, joint optimization of the fitted generator, mixtures of topologies and finite-sample search remain outside this result.

## Verification

From the package directory, run

```sh
python3 checks/verify.py
cd lean
python3 scripts/sync_palomar.py
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```

The [challenge](lean/palomar/RareLandscape/Challenge.lean) imports the mathematical definitions and has intentional proof placeholders. The [solution](lean/palomar/RareLandscape/Solution.lean) imports the [proof library](lean/RareLandscape/Main.lean). The [Comparator configuration](lean/palomar/RareLandscape/comparator.json) and [alignment](lean/palomar/RareLandscape/formalization.yaml) describe the targets in the [standalone archive](submission.zip).
