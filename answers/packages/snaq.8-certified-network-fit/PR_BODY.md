# A finite-sample test for a network family

[Manuscript](docs/paper.pdf) · [Implementation](checks/network_fit.py) · [Formalization](docs/FORMALIZATION.md)

For a finite family of population networks, a shared grid of transformed coalescent lengths and inheritance probabilities gives converging lower and upper bounds on the infimum of averaged quartet likelihood ratios. The lower bound controls finite-sample rejection error even when grid precision depends on the observed data. The method applies to all simple rooted binary networks on fixed labels with at most a given number of hybridizations. Separate exact row profiles cover tree rays and a four-cycle of specified order.

Cai and Ané assess a proposed network. The extension tests an entire family with one common topology and parameter vector across the rows. It assumes correct positive row marginals, independent parental choices by lineages, free coalescent edge lengths and a fixed observation horizon. The grid can grow exponentially in parameter dimension. Equality at the threshold can remain undecided. A rejection concerns the specified model family and cannot by itself establish a historical hybridization count.

The numerical decision uses the lower endpoint for rejection and the upper endpoint to certify that the infimum is below threshold. The [examples](README.md) specify both the model and the sampling interpretation.
