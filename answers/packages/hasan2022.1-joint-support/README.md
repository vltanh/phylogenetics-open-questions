# Joint finite-sample distance draws for phylogenetic placement

The [catalogue question](../../../questions/hasan2022.1.json) asks for a parametric replicate of the full distance vector. The count sampler supplies the requested joint mechanism, including a plug-in construction from a fitted query placement. It covers independent sites within a class and a category drawn once per alignment. The guarantee concerns support under the specified model. It does not infer the placement, check model fit or establish empirical calibration.

[Paper](docs/paper.pdf) | [Source](docs/paper.tex) | [Verification](VERIFICATION.md) | [Sampler](checks/joint_sampler.py) | [Tests](checks/verify.py) | [Results](checks/results.json)

## Joint draws

Use `--sampler finite` to sample the entire vector of score averages. The sampler propagates counts by category, query nucleotide and parent state. Each child uses fresh random choices conditional on its parent's counts. The siblings inherit dependence from the same parent. Use `--class-scope site` to redraw the category per site or `--class-scope alignment` to fix it once per replicate. The query nucleotide varies across sites in both cases.

```sh
python3 checks/joint_sampler.py checks/example.json --sampler finite --sites 1000 --jc-distances
python3 checks/joint_sampler.py checks/example.json --sampler finite --class-scope alignment
python3 checks/joint_sampler.py checks/example.json --sampler gaussian --jc-linearization --exact-moments
```

The finite mode returns exact score fractions as strings. The optional JC distance field contains floating-point distances or `null` at saturation. Keep every replicate in the denominator for unconditional support.

The default `gaussian` mode matches the covariance of the score averages in real arithmetic. Its draws can leave the mismatch range. `--jc-linearization` applies a first-order transformation at the model mean. `--exact-moments` computes dense rational one-site moments for small models.

## Supplied placement

For a stationary JC model, root the fitted tree at the query and list vertices in parent-before-child order. The root has null parent and null length. Each other length measures substitutions per site. The following JSON illustrates the short input form.

```json
{"parents":[null,0,1,1],"lengths":[null,0.2,0.1,0.3],"references":[2,3]}
```

The adapter rounds exponential fidelities to machine precision and then treats them as rational probabilities. The [general input](checks/example.json) supplies `states`, `parents`, `references` and `classes`. Each class gives a weight, a root distribution and a transition matrix for each child with a null entry for the root. A class can override `parents` and `references`. Use rational strings for exact probabilities. Optional `scores` are indexed by output, query state and reference state. The default is the mismatch indicator.

## Placement support

Pass a deterministic placement function to `placement_support`. The example below runs from `checks/` and classifies the closer reference. A placement method can instead return any hashable edge or clade label. Specify how ties and saturation affect the decision.

```python
from random import Random
from joint_sampler import FiniteSampler, jc_placement, jc_distance, placement_support

model = jc_placement([None, 0, 1, 1], [2, 3], [None, 0.2, 0.1, 0.3])
def decide(scores):
    a, b = map(jc_distance, scores)
    if a is None or b is None:
        return "saturated"
    if a == b:
        return "tie"
    return "left" if a < b else "right"

print(placement_support(FiniteSampler(model), decide, Random(7), 100, 500))
```

For a fixed event, the probability of an absolute simulation error at least `ε` is at most `1/(4Bε²)` for `B` independent draws from the model. This bound concerns Monte Carlo error conditional on the placement and kernels.

## Reproduction

Run `python3 checks/verify.py` and `python3 checks/source_audit.py` with PyYAML installed. [Project paths](SUBMISSION.md) describe the pinned verification and [source archive](submission.tar.gz).
