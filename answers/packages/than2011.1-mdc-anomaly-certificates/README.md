# Anomaly zones for minimizing deep coalescences on rooted species trees

**than2011.1** · Claimed · AI reviewed and Lean verified

For any rooted binary species tree with one sample per taxon, the expected number of extra lineages can be minimized by computing a weight for each candidate clade and comparing optimal splits. The [paper](docs/paper.pdf) gives necessary and sufficient tests for strict anomalies, optimal ties and unique recovery at every vector of positive internal branch lengths. It describes the comparison regions by rational polynomial signs in survival coordinates. Varying a branch above a clade of $m$ leaves gives at most $m-1$ positive zeros per comparison unless it vanishes identically.

On a balanced four-leaf clade with an outgroup the test reduces to the signs of $J$ and $P$ after ordering the cherries. As the survival on the branch above the balanced clade increases, the species tree goes from a unique optimum through a tie to a strict anomaly. In the region $J>0>P$ every rooted nearest-neighbor interchange raises the cost while a more distant tree attains a strictly lower global minimum. The [block construction](EXTENSIONS.md) gives strict local obstructions at every larger size.

## Exact calculator

Run [anomaly.py](anomaly.py) with Python 3.11 or later. The [example](examples/local.json) gives the species tree as binary pairs of distinct leaf names. Each proper internal clade gets its survival $q=\exp(-t)$ as a quoted rational number strictly between zero and one. Use no entry for a terminal branch or the root.

```sh
python3 -B anomaly.py examples/local.json
python3 -B anomaly.py examples/local.json --census
python3 -B anomaly.py examples/local.json --axis a b c d
```

The default output includes an optimal tree, the optimum count, the improvement over the species tree and the least gap among rooted nearest-neighbor interchanges. In the example the improvement is $651578183/60000000000$ and the least local gap is $1668441817/60000000000$. The census compares all topologies with the reference, including the reference itself in the equality count. The axis option gives the contrast polynomials for the named clade grouped by equal coefficient vectors, with multiplicities. These optional enumerations can use substantially more memory than the minimum calculation.

## Reading and verification

- [Mathematical guide](docs/paper.md), [manuscript source](docs/paper.tex) and [source question](docs/REPORT.md)
- [Paper to Lean correspondence](docs/FORMALIZATION.md) and [formalization metadata](lean/palomar/MDCAnomaly/formalization.yaml)
- [Verification instructions](VERIFICATION.md) and [independent calculations](checks/VERIFICATION.md)

The finite mathematical results use prescribed merger weights and a bounded residual mixture for block substitution. The manuscript derives their interpretation in the continuous-time coalescent.
