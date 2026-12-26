# Statistical stopping in CAMUS

Simultaneous quartet tests give a lower confidence bound on the reticulation count for a correct CAMUS base in a displayed-tree coalescent mixture. A cumulative product test allows repeated checks after each locus. In paired simulations with multiple reticulations the stopping rules reduce overestimation but can miss weak signals. The budget scores $0,2,2,3$ occur even with feasible evidence, so stopping at the first equality can miss a necessary edge.

The experiment compares inferred counts, displayed quartets and softwired clusters on complete gene trees simulated under a known base. The fixed-sample rule recovers the count given sufficiently strong witnesses with disjoint supports. The repeated-check rule controls overestimation for independent identically distributed loci. Exact display recovery can leave edge direction ambiguous. Independent lineage switches can invalidate the population criterion.

[Question source](https://doi.org/10.1093/bioinformatics/btag245) · [Paper](../../../answers/packages/camus.3-quartet-stop/docs/paper.pdf) · [Proof map](../../../answers/packages/camus.3-quartet-stop/README.md) · [Experiments](../../../answers/packages/camus.3-quartet-stop/docs/SOURCES.md)
