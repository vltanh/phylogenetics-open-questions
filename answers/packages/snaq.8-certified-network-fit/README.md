# Certified goodness of fit for network concordance-factor models

[Question snaq.8](../../../questions/snaq.8.json) · [Manuscript](docs/paper.pdf) · [Lean proof map](docs/FORMALIZATION.md) · [Reproduction](SUBMISSION.md)

For a finite family of population networks, a shared grid of transformed coalescent lengths and inheritance probabilities gives converging lower and upper bounds on the infimum of averaged quartet likelihood ratios. The lower bound controls finite-sample rejection error even when grid precision depends on the observed data. The method applies to all simple rooted binary networks on fixed labels with at most a given number of hybridizations. Separate exact row profiles cover tree rays and a four-cycle of specified order.

## Interpreting the test

Cai and Ané assess a proposed network. The extension tests an entire family with one common topology and parameter vector across the rows. It assumes correct positive row marginals, independent parental choices by lineages, free coalescent edge lengths and a fixed observation horizon. The grid can grow exponentially in parameter dimension. Equality at the threshold can remain undecided. A rejection concerns the specified model family and cannot by itself establish a historical hybridization count.

Each row is a quartet observed over independent loci. Rows can share loci and be arbitrarily dependent. Fix the quartet selection, row weights, predictive distributions and family before observing the test data, or select them using independent training data. The test averages ratios of whole-word probabilities and takes their infimum over the null family.

For a level $\alpha$ test, reject when the certified **lower bound** reaches $1/\alpha$. An upper bound below that threshold certifies that the exact test cannot reject. A bracket crossing the threshold calls for more numerical precision. Testing more grid points on the same observations preserves error control. Collecting additional loci according to their test results requires a different stopping rule.

## Running a joint fit

```sh
python3 -B checks/network_fit.py examples/shared_tree.json
python3 -B checks/network_fit.py examples/hybrid_cap.json
```

In `network_grid` mode, `taxa` gives the size of the label set starting at zero. The `cap` is an inclusive upper limit on hybrids. The nonnegative integer `grid` specifies the precision $k$ with coordinates $(j+1)/(k+2)$ for $0\le j\le k$. Each row has ordered, distinct `tips`. Its `counts` refer to the first tip paired with the second, third and fourth tips in that order. The optional `weight` defaults to equal weights. Enter fractions such as `"1/20"` as strings.

In the [tree example](examples/shared_tree.json), each quartet uses a separate block of loci and fits some tree ray. The common-topology lower bound $3937/45$ exceeds $20$. In the [hybrid example](examples/hybrid_cap.json), the grid score $256/945$ is below threshold. The graph enumeration and grid are intended for small instances.

## Local profiles and numerical candidates

| Mode | Prespecified null and calculation |
| --- | --- |
| `finite_models` | Minimize over [numerical CF tables](examples/finite_models.json). The list defines the entire null. |
| `tree_rays` | Optimize a [major probability](examples/tree_signal.json) over $[1/3,1]$ for a fixed major category or each possible category. |
| `four_cycles` | For a [fixed cycle order](examples/four_cycle_order_signal.json), specify the nondisplayed category in each row. The closure maximum equals the supremum over finite positive parameters. |
| `saturated` | Relax to unrestricted marginals. The resulting evidence cannot exceed one. |

Local envelopes can ignore constraints between rows. The [joint implementation](checks/network_grid.py) compiles the entire network at each topology and uses the same numerical parameters in all rows. See [statistical context](RESEARCH.md) for the model assumptions and limits.
