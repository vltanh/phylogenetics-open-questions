# Complete caterpillar distances in discrete coalescent tree space

**Result status: Claimed.** The original authors’ full complexity question is answered for arbitrary labelled caterpillars, arbitrary cherries, and arbitrary valid integer event times. The pinned Lean package builds and its 303 exported proofs pass the kernel axiom audit. The discrete theorem takes the published shortest-path input and finite affine interval subdivision as explicit premises.

Question: `collienne2021-discrete.1` in [questions.tsv](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv). The catalogue writes `O(√n log n)`. The primary source’s Section 4.2 and Corollary 2 actually ask for **O(n√(log n))**. The former is sublinear and impossible for explicit raw inputs; the paper gives a linear input-probe lower bound. The latter is attained by the new formula and the published inversion-counting algorithm.

## Result

There are `n` leaves and `N=n−1` internal nodes. Number the occupied internal ranks from zero. Subtract each internal node’s occupied rank from its integer event time. For leaf `a`, let `h[a]` and `g[a]` be its parent heights after this subtraction in the source and target.

Let `K` be the RNNI distance between their ranked topologies. Then the complete discrete distance is

```text
DCT_distance = K + sum_a |h[a] − g[a]|
                 − 2 min_a max(h[a],g[a])
                 + min_a h[a] + min_a g[a].
```

The height calculation takes **O(n)** operations. The published ranked-caterpillar distance reduces to one ordinary permutation inversion count plus a linear record scan. Together these give:

| Version | Time | Scope |
| --- | --- | --- |
| Theoretical word-RAM algorithm | O(n√(log n)) | Full DCT distance, using the Chan–Pătraşcu inversion backend |
| Supplied practical algorithm | O(n log n) | Full DCT distance, including `K`, using a Fenwick tree |
| Continuous caterpillar L1 distance | O(n) arithmetic operations | Weak times, tied refinements, and disjoint cherries |

The word size is O(log m + log n), so arbitrary binary-encoded heights are handled without iterating over `m`. The practical implementation uses O(n) storage and an iterative raw-tree parser. It returns the distance and an optional arithmetic certificate. An expanded shortest path may be much longer than the input.

## Why the formula is exact

The physical caterpillar is represented by its labelled attachment heights, with the minimum attained at least twice. In a fixed cherry chart, internal-clock L1 length is the sum of leaf-height changes minus the duplicated minimum-height change.

Write `M=min_a max(h[a],g[a])`. The route

```text
h → max(h,M) → max(min(h,g),M) → max(g,M) → g
```

uses four legal cherry-chart segments. The first two retain a source cherry, and the last two retain a target cherry. Its cost is exactly the displayed height formula. A Lipschitz potential proves that every competing caterpillar path costs at least this much. Finite ranked-chamber refinement preserves the cost.

The discrete result then follows from an exact rank-staircase identity and a finite-grid metric transfer. The relevant companion proof sources are included here. Published FindPath+ shortestness and **DCT** caterpillar convexity supply the external graph facts. The latter supplies a caterpillar witness for the value of the unrestricted FindPath+ path.

## Files

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Status and original scope](STATUS.md), [source audit](SOURCE_AUDIT.md), [statement correspondence](THEOREM_MAP.md), and [verification record](VERIFICATION.md).
- [Practical algorithm](checks/caterpillar_distance.py) and [independent checks](checks/verify.py).
- [Standalone Challenge](lean/palomar/CaterpillarDistance/Challenge.lean), [full Solution](lean/palomar/CaterpillarDistance/Solution.lean), [comparator](lean/palomar/CaterpillarDistance/comparator.json), and [submission metadata](lean/palomar/CaterpillarDistance/formalization.yaml).
- [Submission archive](palomar-submission.zip), [SHA-256 digest](palomar-submission.sha256), and [source manifest](submission-manifest.json).

## Run the algorithm

Leaves are the labels `0,...,n−1`; an internal node is `[time,left,right]` in JSON, or `(time,left,right)` in Python.

```python
from checks.caterpillar_distance import distance, make_tree

source = make_tree([0,1,2,3], [2,7,11])
target = make_tree([2,3,0,1], [3,5,14])
print(distance(source, target))                       # 21
print(distance(source, target, certificate=True))     # K=3, height part=18
```

For a JSON file containing `source`, `target`, and optionally `m`:

```sh
python checks/caterpillar_distance.py input.json
```

Validation and packaging commands do not invoke Lean:

```sh
python checks/verify.py
python lean/scripts/sync_submission.py --check
python checks/verify_metadata.py
python checks/build_submission.py --check
```

The independent checks cover 52,896 small-graph pairs, 2,956 ranked permutations, 920 random general-engine comparisons, exact four-piece paths, 100-digit clocks, and a 20,000-leaf input. See the [verification record](VERIFICATION.md) for the pinned Lean audit and the [statement correspondence](THEOREM_MAP.md) for the formal premises.
