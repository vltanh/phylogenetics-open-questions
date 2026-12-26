# Linear selection in generalized neighbor joining

**Claimed · pearson1999.3.** The 1999 GNJ paper asks whether it can avoid sorting all candidate joins at every iteration. The algorithm here selects the same quality records and the same cheapest records in each topological distance group under a fixed tie priority. Each candidate's distance to the best tree costs constant time after preprocessing. The full time bound drops to **O(Kn³)** in the authors' scoring model. [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question, pp. 807 and 815](https://doi.org/10.1093/oxfordjournals.molbev.a026165)

The unit of selection is a parent and proposed join. Several histories can yield the same topology. The source leaves undersized diversity groups unspecified. The implementation supports both clipped quotas and capacity-aware redistribution. They agree whenever every group can supply its published quota. Reference and accelerated selection use the same cross-parent costs and arbitrary ties resolved in the same history order. The paper compares the method with the classical selection and tree-comparison results used in the proofs.

## Runnable selector

The Python entry point accepts an ordered list of parents, the leaf count, a repeatable score callback and the quality and diversity budgets. Each parent is its central list of active components. A leaf is an integer and a resolved component is a pair of components. The score callback supplies the chosen GNJ evaluator's cross-parent candidate costs. Supply a reusable zeroed byte array of size n² to reuse the reference table across layers.

```python
from selector import select

parents = [[(0, 1), 2, 3, 4], [0, (1, 2), 3, 4]]
costs = [[3, 1, 2, 2, 3, 0], [4, 1, 1, 3, 2, 0]]
def score(parent, i, j):
    index = i * (7 - i) // 2 + (j - i - 1)
    return costs[parent][index]

beam = select(parents, 5, score, quality=2, diversity=3)
```

Run from this directory with Python 3. The independent reference constructs complete candidate topologies and full sorts, and checks selected history order as well as membership.

```sh
python -B checks/test_selector.py
```

The checks cover **24,794** individual distance tiers, **3,696** selected beams and **3,840** quota vectors. [Selector](checks/selector.py) · [Reference checks](checks/test_selector.py)

## Lean and Palomar

**Lean verified.** The pinned full build, all six original targets, NanoDa and Lean pass. The enforcing whole-project audit checks 24 declarations with only standard axioms. All seven original library statements and every original Lean source/configuration are unchanged. The six public statements cover safe threshold pruning, preservation under future arrivals, groupwise pruning, the nominal quota identity, the one-split distance update and the interval lookup criterion. The proof text and Python code supply the traversal and complexity arguments. The shared definitions, Challenge/Solution pair, comparator settings, metadata and audit driver follow the reference layout. Actual source and kernel evidence is recorded in the verification packet. [Lean source](lean/LinearGNJ/Results.lean) · [Challenge](lean/palomar/LinearGNJ/Challenge.lean) · [Solution](lean/palomar/LinearGNJ/Solution.lean) · [Metadata](lean/palomar/LinearGNJ/formalization.yaml) · [Credits](docs/CREDITS.md)

The root-level package is on the standalone branch `palomar/pearson1999.3-linear-gnj-selection`. The Lean project root is `lean/`.

[Source review and exact scope](docs/VERIFICATION.md) · [Review packet](SUBMISSION.md) · [Checked standalone archive](submission.zip).
