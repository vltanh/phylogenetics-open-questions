# Quadratic search for Bayes trees under squared path difference

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Search](spr.py) · [Lean statements](lean/palomar/SPRScoring/Solution.lean)

On unrooted binary trees under empirical squared unit-edge path difference, a full SPR sweep and a best TBR move each take O(n²) arithmetic operations after posterior summarization. Extending strict NNI descent with SPR and then TBR never increases empirical risk. SPR escapes a strict NNI minimum on five taxa. Eight taxa are necessary and sufficient for TBR to improve an SPR minimum, even at a strict SPR minimum that is the unique posterior mode.

[Huggins et al.](https://doi.org/10.1093/sysbio/syr021) ask about larger moves in their hill-climbing search. The score for moving both ends of an edge equals the sum of the separate scores minus the original score, plus twice the total weight times the product of the changes in total leaf depth. This makes a search over all pairs of attachments possible in linear time per cut.

On the [posterior benchmarks](checks/benchmark.py), regrafting after interchange descent reduces risk from every tested uniform start. No tested move improves the sampled modes. From the seventh listed tree in DS4, an SPR after NNI reduces total loss from 544982934 to 426689228. The [eight-taxon example](checks/verify.py) has a strict SPR minimum at the posterior mode. TBR reduces total loss from 107 to 103 in one move.

## Search

Use an adjacency dictionary of sets with taxa numbered from 0 to n−1 and distinct internal labels at least n. Supply positive total weight `W` and a dictionary `A` of weighted distance sums indexed by pairs `(i,j)` with `i < j`. Use integer or rational values for exact comparison. The returned score omits the common weighted sum of squared posterior distances.

```python
from spr import descend

for method in ("NNI", "SPR", "TBR"):
    tree, value, moves = descend(tree, n, W, A, method)
```

## Checks

Run from the package directory with Python 3.10 or later and assertions enabled.

```sh
python3 -B checks/verify.py
python3 -B checks/benchmark.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

[Reconstruction](checks/verify.py) compares the sweep with explicit attachment pairs, tests rational envelope queries and enumerates binary topologies for the mode example. [Benchmark inputs](checks/posterior.json) contain the weighted distance summaries and starting edges from [Zhang’s topology samples](https://github.com/zcrabbit/vbpi-nf/tree/ba68c5d3beba22c94aa79f68ee0631f6d222432b/data/raw_data_DS1-11). To regenerate the JSON, place each DS1 through DS4 `rep_1` file in a common directory under its original name, such as `DS1.trprobs`. Run `python3 -B checks/benchmark.py DIRECTORY`. The script checks the SHA-256 digests before writing to standard output. The default run uses the local summaries. Its raw rows list dataset, n, weight, start and pairs of accepted moves and total loss for the NNI stage, the SPR stage, the TBR stage, direct SPR and direct TBR.

## Formal scope

Lean proves the graft distances for simple graphs, the score and moment identities under the indicated membership conditions, the lower envelope comparisons, the weighted cherry example and the sharp local separation in binary branch encodings. The threshold uses the coupled score. The manuscript identifies the tree neighbourhoods, justifies the traversal and counts operations. Python checks global optimality on the eight-taxon example and the empirical comparisons.

[Definitions](lean/SPRScoring/Defs.lean) · [Independent challenge](lean/palomar/SPRScoring/Challenge.lean) · [Comparator](lean/palomar/SPRScoring/comparator.json)

| Declaration in `SPRScoringChallenge` | Manuscript |
|---|---|
| `graftGeometry` | Lemma 2, distances in the grafted graph |
| `subdivisionCharge` | Section 2, unit increase |
| `crossMoment` | Section 2, heights at the attachment |
| `increment` | Equation (1), charge increment |
| `singleCross` | Section 2, cross contribution |
| `residualCharge` | Equation (2), cancellation on the residual side |
| `heightStep` | Equation (3), changes of the height moments |
| `coupleCross` | Equation (4), cross terms under joint reconnection |
| `combine` | Section 3, evaluating the joint score |
| `discard` | Section 3, deletion at the tail |
| `advance` | Section 3, monotonicity of a query comparison |
| `front` | Section 3, minimum on a list with increasing intersections |
| `strictTrap` | Proposition 3, weight two |
| `values5` | Proposition 3, losses at the displayed trees |
| `weightedTrap` | Proposition 3, optimum and NNI threshold |
| `escape` | Proposition 3, threshold for an improving regraft |
| `threshold` | Theorem 4, lower bound under the joint score |
| `mapBarrier` | Theorem 4, all proper regrafts and the joint witness |
