# Source audit for didelot2026.2

## Model and question

The [preprint](https://doi.org/10.64898/2026.11.04.764181) by Didelot, Falush and Wilson proposes a third state in the Discussion on page 16, lines 381–384. The question concerns a lower and a higher divergence for imports, motivated by within-population and outside sources. The split here keeps one effective exit probability. An origin tag can persist with the class, even though the tag itself need never be observed.

The [ClonalFrame2 branch calculation](https://github.com/xavierdidelot/ClonalFrame2/blob/5bfa6027291203369264b1a1cf726ca3580c554e/src/Tree.cpp#L455-L524) conditions on endpoint rows. For positive parameters the active exit formula uses `expm1(rate * length * extent)` in the denominator. The stationary initial row enters a transition, then a diagonal letter factor. Repeated matches use the transition followed by products of match and transition matrices. The implementation rescales intermediate rows. The paper uses their unscaled mathematical weights. A specified different letter has one third of the mismatch probability. The factor cancels between models conditional on the same endpoint rows. A full tree calculation also has a root factor and may integrate over reconstructions.

The [ClonalFrameML model](https://doi.org/10.1371/journal.pcbi.1004041) provides the earlier two-state branch context. The [fastGEAR study](https://doi.org/10.1093/molbev/msx066) uses information across lineages. In this model the within-population fraction requires an explicit relation between origin and class. Its sharp bounds are conditional on such a relation. The positive-rate parametrization and finite conditional likelihood exclude empirical fitting, assignment of particular segments and evaluation of software on biological samples.

## Identifiability

* [Allman, Matias and Rhodes, Theorem 6](https://arxiv.org/pdf/0809.5032) gives a generic five-observation result for binary output and three hidden states.
* [Schönhuth, Theorem 7.1](https://arxiv.org/pdf/1101.3712) gives a generic algebraic reconstruction from finite binary word probabilities.
* [Alexandrovich, Holzmann and Leister, Theorem 1](https://arxiv.org/pdf/1404.4210) uses seven observations at three states, assuming stationarity, an ergodic full-rank transition and distinct emission distributions.

The fork has structural zeros, tied exit probabilities and potentially tied emission means. Genericity on an unconstrained parameter space does not ensure identification on this subset. The scalar moment inverse covers every separated fork, including a zero centre contrast. Distinct centre and class means permit a shorter inverse when the centre is known. Equal class means and singular transitions have exact binary representations.
