# Waterman's suspended-candidate scan has cubic worst-case cost

**Claimed · waterman1984.2.** Waterman proposed suspending an older gap origin until it can again compete with a cheaper new origin. For the scheduled scan on p. 336, there is a four-letter family requiring a cubic number of candidate evaluations even with constant-time crossover arithmetic. The eager version that rechecks all retained origins on a winning insertion also has cubic worst-case cost. The manuscript specifies both schedules and proves the bounds for weak and strict crossover conventions. [Original algorithm](https://doi.org/10.1016/S0022-5193(84)80037-5)

The input strings have length 16m. On each of m+1 rows, at least 2m−1 old origins wake in time to be scanned through each of m+1 consecutive columns. A later origin stays strictly best throughout. The new opener is too expensive to suspend any of those old origins again. All examples use the same four-letter substitution metric. The strictly concave gap penalty varies with input length. The worst case for one gap function fixed across all lengths remains open.

Miller and Myers reported empirical cubic behavior for a Waterman implementation and gave faster lower-envelope algorithms. The previous repository result for question 1984.1 treats historical candidates whose example can be permanently pruned. Here the lower bound persists after suspension and permanent pruning. [Miller and Myers](https://doi.org/10.1016/S0092-8240(88)80016-8)

## Paper and checks

The [three-page paper](docs/paper.pdf) includes the construction and both complexity proofs. [Editable source](docs/paper.tex)

Run `python3 checks/verify.py`. The implementation computes the unrestricted block-gap prefix costs. The checker then compares each scheduled row minimum against every possible origin, and compares closed-form crossover times against binary search. At lengths 16, 32, 48, 64 and 96 the old-candidate counts in the lower-bound rectangle were 8, 36, 96, 200 and 588 for either lazy wake convention.

## Lean and Palomar

The [Palomar package](lean/palomar/WatermanScan) contains nine uncompiled target statements. The [proof draft](lean/WatermanScan/Bounds.lean) contains six written benchmark proof bodies. Three formal proof obligations remain: deriving the optimal prefix scores over unrestricted alignment paths, the lazy rectangle bound and the eager early-column bound. The paper proves all three. The draft defines the row scan and counts its actual probes. The source structure, metadata, target names and shared definitions were checked. Lean compilation and kernel verification are pending.
