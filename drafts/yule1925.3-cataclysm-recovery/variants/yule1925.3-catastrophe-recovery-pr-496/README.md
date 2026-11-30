# [Claimed] Exact catastrophe-recovery law for genus sizes

**Question:** `yule1925.3` (1925, p. 60). **Status.** The pinned Lean build and four Solution axiom checks passed. The original per-genus generic-mutation model is retained. All finite pre-catastrophe ages, nonzero independent survival probabilities, recovery durations, and positive rates are covered. The statistic is normalized expected counts, not expected random empirical proportions.

- [Manuscript source](docs/paper.tex): derivation, exact size probabilities and tails, arbitrary finite catastrophe recursion and exponential forgetting.
- [Sources and duplicate audit](SOURCES.md).
- [Lean definitions](lean/YuleRecovery/Defs.lean) and [proof draft](lean/YuleRecovery/Main.lean).
- [Palomar challenge](lean/palomar/YuleRecovery/Challenge.lean), [solution](lean/palomar/YuleRecovery/Solution.lean), [comparator](lean/palomar/YuleRecovery/comparator.json).
- [Reproduction](REPRODUCE.md).

The central theorem rewrites the recovered probability-generating function as an explicit integral with a single atom. The new-genus contribution is unchanged by the old history; its weight is one minus exp(-gamma*t). The old-history contribution admits an exact update. The main law agrees with the [primary recovery package](../../README.md) in geometric success-probability coordinates. This variant gives a geometric bound on the omitted tail when truncating the finite-age law. The manuscript supplies the stochastic interpretation and probability extraction. Lean checks the rational and integral identities and the event bound using only `propext`, `Classical.choice`, and `Quot.sound`. The integration replay passed 4,608 rational kernel cases and 576 mixture cases. Comparator and NanoDa replay remain pending.

Related question `yule1925.2` asks about fitting to the original two-parameter family; that question is not claimed here.
