# [Claimed] Exact catastrophe-recovery law for genus sizes

**Question:** `yule1925.3` (1925, p. 60). **Mathematical status: Claimed**, not kernel-verified or peer reviewed. The original per-genus generic-mutation model is retained. All finite pre-catastrophe ages, nonzero independent survival probabilities, recovery durations, and positive rates are covered. The statistic is normalized expected counts, not expected random empirical proportions.

- [Manuscript source](docs/paper.tex): derivation, exact size probabilities and tails, arbitrary finite catastrophe recursion and exponential forgetting.
- [Sources and duplicate audit](SOURCES.md).
- [Lean definitions](lean/YuleRecovery/Defs.lean) and [proof draft](lean/YuleRecovery/Main.lean).
- [Palomar challenge](lean/palomar/YuleRecovery/Challenge.lean), [solution](lean/palomar/YuleRecovery/Solution.lean), [comparator](lean/palomar/YuleRecovery/comparator.json).
- [Reproduction](REPRODUCE.md).

The central theorem rewrites the recovered probability-generating function as an explicit integral with a single atom. The new-genus contribution is unchanged by the old history; its weight is one minus exp(-gamma*t). The old-history contribution admits an exact update. The paper proves the stochastic interpretation and PMF extraction; Lean targets the exact rational and integral identities and event bound. No Lean compilation or Comparator result is asserted. The challenge contains intentional sorry placeholders, the solution and main draft do not. The Palomar layout is prepared for validation, not asserted submission-ready until the toolchain and Comparator pass.

Related question `yule1925.2` asks about fitting to the original two-parameter family; that question is not claimed here.
