# Refining the weighted variable-group correlation method

**Literature answer with Claimed extensions · sokal1958.3.** Sokal and Michener observed that merging a group of stems could push its correlation with another group above the level at which its own members joined. For their two-stem example with within and cross bounds of 0.9, the sharp upper bound is **0.9233805**. For arbitrary group sizes, if both within-group means are at least r and the cross mean is at most r−δ, the largest possible positive reversal, taking the supremum over r and group sizes, is **max(0, 1−2√δ)**. The threshold δ = 1/4 is sharp. The paper's empirical admission drop of 0.030 does not by itself guarantee the two-group separation hypothesis. [Draft paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original paper, pp. 1432–1437](https://www.biodiversitylibrary.org/part/385476)

For any number of groups we characterize all raw composite covariance matrices under within- and between-block intervals, including singular cases. A requested normalized correlation matrix can be tested in O(p³) rational operations for p groups. A successful test returns exact group-mean variances. Its witness realizes the target by a constant-block correlation matrix. The accompanying routines update a supplied multiway merge history in O(n²) total operations and repair its drawing heights in linear time.

Sokal and Rohlf (1962, pp. 33–34) explicitly modify the original weighted variable-group method into pair-group variants and replace its correlation-of-sums averaging rule. That verified published refinement answers the broad original request. The interval-target algorithm and sharp reversal bounds here remain Claimed. [Published refinement](https://doi.org/10.2307/1217208)

## Runnable tools

Run the checks from this directory with Python 3.

```sh
python -B checks/test_composites.py
```

The following example requests a composite correlation of one half. Within the first group all distinct correlations are zero. The second group is a singleton. The returned variances give a positive semidefinite witness.

```python
from fractions import Fraction as F
from checks.composites import attain

target = [[1, F(1, 2)], [F(1, 2), 1]]
variances = attain(target, [2, 1], [(0, 0), None], {(0, 1): (0, 1)})
assert variances == [F(1, 2), F(1)]
```

Input correlation limits and targets can be integers or fractions. The decision uses rational arithmetic, including the positive-semidefinite check and multiplicative difference constraints. It returns `None` for an unattainable target. The separate `merge` function takes the children chosen by the clustering procedure and updates a current normalized Gram matrix. [Implementation](checks/composites.py) · [Independent checks](checks/test_composites.py)

The checks cover **3,750** analytic two-group or explicit multiparty matrix targets, plus separate inconsistent and indefinite targets, **116** multistem updates against explicit vectors, and **243** enumerated tree-height fits. The constant-block PSD criterion, signed difference-constraint representation and tree isotonic regression are credited in the prior-work section. The neighboring `sokal1958.1` studies the sampling law for an admission drop. [Prior-work credits](docs/CREDITS.md)

## Lean and Palomar

**Lean verified.** All nine original targets pass the pinned build, target audits, NanoDa and Lean. The enforcing whole-library audit checks 47 declarations with only standard axioms. Two proof bodies needed escaped line breaks repaired; all original theorem statements, definitions, Challenge/Solution files and configurations are unchanged. Formal coverage is the variance and mean/contrast algebra, signed-potential implications, scalar envelope/gap bounds and height inequalities. The actual matrix lift, feasibility decision algorithm, complexity, limiting sharpness and merge-history bridges are manuscript proofs. [Library](lean/CompositeCorrelation/Results.lean) · [Challenge](lean/palomar/CompositeCorrelation/Challenge.lean) · [Solution](lean/palomar/CompositeCorrelation/Solution.lean) · [Metadata](lean/palomar/CompositeCorrelation/formalization.yaml)

The standalone branch is `palomar/sokal1958.3-composite-correlation` and the Lean root is `lean/`.

[Source review and formal coverage](docs/VERIFICATION.md) · [Review packet](SUBMISSION.md) · [Checked standalone archive](submission.zip).
