# Centered-square quartet scores for inferring the tree of blobs in the anomaly zone

[Paper](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Lean statements](lean/palomar/AnomalyScore/Challenge.lean) · [Proof map](docs/FORMALIZATION.md) · [Verification](SUBMISSION.md)

Across a network cut, a quartet can have concordance factors $(p,q,q)$ with $p<q$. Scoring each entry $x$ by $(3x-1)^2$ gives the distinguished topology an advantage of $3(p-q)^2$ in either ordering. The [starting-tree algorithm](lean/AnomalyScore/StartDefs.lean) uses only rows containing a fixed reference taxon. For each candidate cluster away from that taxon, every pair in the cluster must beat every outside taxon in the rooted quartet comparison.

The [network theorem](lean/AnomalyScore/Coalescent.lean) answers the starting-tree question in [Section 10 of Rhodes et al.](https://doi.org/10.64898/2026.05.28.728501). Using this start and the [line-test variant of ECToBlob](https://github.com/formal-phylogenetics/lean4-ectoblob/tree/55dc16f1a3d24d1ed8e2681a8537809c21b648ef) on the **same sample** recovers the tree of blobs with probability tending to one. This holds simultaneously for every reference and option under the network multispecies coalescent with independent inheritance and generic parameters, when the vertices in nontrivial blobs have degree at most three. Blob level is unrestricted. At a fixed inheritance correlation, the theorem requires the line conditions in the paper.

## Inference and sampling

For $m$ independent true binary gene trees, let $\gamma>0$ bound $|p-q|$ from below on the true displayed quartets containing the reference. When these rows have the cut pattern, the [starting-tree failure probability](lean/AnomalyScore/Start.lean) is at most

$$
2\binom{n-1}{3}\exp(-2m\gamma^2/9).
$$

The [prefix sweep](checks/anchor.py) takes cubic time for the start with unit-cost CF access. The paper analyzes its running time. The [integer Lean program](lean/AnomalyScore/IntegerDefs.lean) scans the degree-based candidate sets and tests each directly. The complete line procedure may use quartets outside this collection. Its consistency is asymptotic. A uniform CF row on a true cut can prevent strict separation at exceptional parameters.

## Running the reference programs

```sh
python3 -B checks/anchor.py checks/anomalous_example.json
python3 -B checks/infer.py checks/anomalous_example.json --mode unbiased
```

The [example](checks/anomalous_example.json) has counts `(2,4,4)`. Both methods select `ab|cd`. The programs return starting trees. The mathematical estimator including contraction is `estimate` in [StartDefs](lean/AnomalyScore/StartDefs.lean).

Use a list of distinct `taxa` and a `quartets` array. Each row contains its own ordered `taxa` and either nonnegative integer `counts` or exact `cf` values, such as `["1/5","2/5","2/5"]`. For taxa `a,b,c,d` the row order is `ab|cd, ac|bd, ad|bc`. The anchor program requires every quartet containing the taxon at `--root-index`, defaulting to zero. The optional `--line` mode is for exact population CFs satisfying the line conditions. Equality of the losing centered scores at a strict winner then means equality of the losing CFs.

The [global objective](lean/AnomalyScore/ObjectiveDefs.lean) uses all quartet rows and admits an explicit [near-optimality tolerance](lean/AnomalyScore/Robust.lean). The reference solver enumerates binary trees on small inputs. Use `--weights-only` to export transformed weights. The `unbiased` mode requires counts with row total greater than one. The [sampling theorem](lean/AnomalyScore/Optimal.lean) covers every exact optimum of either objective with the shared sample of gene trees.

The-Anh Vu-Le directed the research. Codex assisted with mathematical analysis, manuscript preparation, formalization and verification. The draft has automated review and local Lean verification. [Apache-2.0](LICENSE).
