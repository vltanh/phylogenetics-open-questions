# Can progressive alignment cycle without a stable guide?

`hogeweg1984.1` · [Hogeweg and Hesper, Section 6, p. 185](https://doi.org/10.1007/BF02257378)

The [draft](../../../answers/packages/hogeweg1984.1-reweighting-cycle/docs/paper.pdf) gives a counterexample to both existence and convergence for the unweighted group-average iteration. With global identity scoring, the gap in the short sequence changes position on successive guides. The score ordering then reverses the choice of which leaf to join to the first cluster. Every update changes the unrooted topology, even if ties are allowed. Opening cost five and zero extension suffice, with a range of nearby penalties.

The optional mutation weights can produce the same instability even with a unique gapless alignment. These examples use the raw group averages of Section 4.3. They do not predict the behavior of the ribosomal data or of the present-day ancestor method.

[Scope](../../../relationships/hogeweg1984.1--answer--hogeweg1984.1-reweighting-cycle.json) · [Proof map and independent checks](../../../answers/packages/hogeweg1984.1-reweighting-cycle/README.md)
