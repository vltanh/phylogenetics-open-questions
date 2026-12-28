# Formalization map

[Manuscript](paper.pdf) · [TeX](paper.tex) · [Proof references](paper_routes.tsv) · [Scope and primary sources](../SCOPE.md)

The [Challenge](../lean/palomar/CoverTransfer/Challenge.lean) imports the statement definitions. Each name below belongs to `CoverTransfer`. The [Solution](../lean/palomar/CoverTransfer/Solution.lean) imports the [proof library](../lean/CoverTransfer.lean). The [target manifest](../lean/scripts/targets.json) gives the order in [Comparator](../lean/palomar/CoverTransfer/comparator.json).

The declaration audit follows uses through private helpers until another mapped result is reached. Results sharing a manuscript label form one proof unit. The [route check](../checks/check_routes.py) compares the cross-references in each numbered proof to those dependencies. Unnumbered passages explain the network realizations, source hypotheses, running times and consequences outside the mathematical interfaces.

## Incidence reductions and local witnesses

### `lem:paths`

A retained word with zero flips is constant. A detour through one between zero endpoints costs at least two. Constant supplier traces are legal and can be free.

- [Paths](../lean/CoverTransfer/Paths.lean) includes `along`, `paid`, `twoEnds`, `costAt`, `legalConstant`, `free`.

### `lem:ports`

The canonical shared order gives distinct ports for every enabled selector and demand. A stable companion rail fixes the owner colour. All inconsistency charges are indexed by incidence. Static assignments and arbitrary within-pass words give the two bounds.

- [Decode](../lean/CoverTransfer/Decode.lean) includes `fixedWord`, `splitRequest`, `paidMismatch`, `passDecoding`, `chargeStatic`, `staticRoutes`.
- [Uncut](../lean/CoverTransfer/Uncut.lean) includes `railSchedule`.
- [Monotone](../lean/CoverTransfer/Monotone.lean) includes `clauseDecoding`, `staticClauseRoutes`.

### `lem:guards`

Front and back requests and the private paths give a charge independent of internal transitions. The concatenation bound discards transitions across pass boundaries. Static switches attain the boundary charge and the required internal bill.

- [Guards](../lean/CoverTransfer/Guards.lean) includes `twoGuards`, `wireLow`, `guardAccount`, `constantWire`, `staticScore`.
- [Monotone](../lean/CoverTransfer/Monotone.lean) includes `clauseUpper`, `clauseLower`.

### `thm:clause`

The minimum of the scaffold, gate, wire, guard and single-demand switching cost is the boundary charge plus the scaled violation optimum. A best decoded pass gives the recovery bound. The factor transfer assumes positive optimum and enough repetitions.

- [Monotone](../lean/CoverTransfer/Monotone.lean) includes `clauseIdentity`, `recoverAssignment`, `repetitionFactor`.

### `thm:uncut`

The paired-demand score has the exact minimum and best-pass bound. A positive binary threshold and the repetition inequality transfer the gap. Hardness of producing the source instances is external.

- [Uncut](../lean/CoverTransfer/Uncut.lean) includes `decodeBest`, `uncutIdentity`, `uncutGap`.

### `lem:dual`

A discarded incoming arc with the specified multipliers violates row (36). The half-valued incident rows hold. The loop instance has integral minimum four plus its number of passes. Summing fractional costs over the realized graph is a paper argument.

- [Alternating](../lean/CoverTransfer/Alternating.lean) includes `omittedDual`, `halfRows`, `relaxationGap`.

### `lem:alt`

The equal-continuation restriction replay with a fixed first parent admits the recorded sequence. Every labelling under those choices costs at least the number of pairs, attained explicitly. The unrestricted score is two for at least two pairs. The distinct union-only pseudocode discussion is in the paper.

- [Alternating](../lean/CoverTransfer/Alternating.lean) includes `replayLeft`, `anyLeftLabelling`, `explicitZig`, `zigMinimum`, `alternatingRatio`.

## Ordinary paths and 2-CNF

### `lem:tracks`

The rank inequalities include ordinary and optional arcs. Paths from reticulations are disjoint. A missed default incurs a charged transition, unanchored paths can be chosen to end at distinct unfixed sinks, and both switching choice and partial-label completion have witnesses.

- [Tracks](../lean/CoverTransfer/Tracks.lean) includes `sameSource`, `disjointTracks`, `splitArcs`, `pathLoss`, `exceptionalBound`, `chooseSwitch`, `completeIndicators`.
- [Formulas](../lean/CoverTransfer/Formulas.lean) includes `optimalTracks`.

### `lem:rows`

Pairwise exclusions represent partial rows. The indicator clauses and the fresh-variable replacement have the stated violation counts.

- [Formulas](../lean/CoverTransfer/Formulas.lean) includes `flagsIff`, `clauseRows`, `splitClause`.

### `lem:reversal`

Backwards implications bound completed changes. Reversing one state's implication telescopes on each track, including unset interior rows.

- [Backward](../lean/CoverTransfer/Backward.lean) includes `arrowSum`, `reverseImplication`, `trackRebate`, `backwardFull`, `edgeBound`, `edgeFull`.

### `lem:decode`

For every tag assignment satisfying the hard implications, the partial flags have a full completion with objective bounded by the soft cost.

- [Tags](../lean/CoverTransfer/Tags.lean) includes `taggedReticBound`, `softDecodes`.

### `lem:encodeTag`

Only tagged exceptions require compatible choices. Every other parent and reversal bit is unrestricted. The full assignment pays exactly its switching optimum.

- [Exact](../lean/CoverTransfer/Exact.lean) includes `parentFit`, `fullBase`, `tagFeasible`, `exactTagFee`, `softEncodes`.

### `thm:budget`

The switch-cost decision and tagged-formula decision agree for any family with the required strength. There is a track choice realizing the unfixed-sink upper bound. The explicit family, hard-row amplification and Almost 2-SAT running time are manuscript arguments.

- [Exact](../lean/CoverTransfer/Exact.lean) includes `budgetReduction`.
- [Formulas](../lean/CoverTransfer/Formulas.lean) includes `omnianBudget`.

### `thm:approx`

With the correct unanchored guess, the bills of the global parent choices sum to at most five times the full objective. The randomized approximation invokes an external algorithm for minimum clause deletion.

- [PairApprox](../lean/CoverTransfer/PairApprox.lean) includes `averageTags`, `approximateTags`.

## Parental and likelihood objectives

### `lem:lineage`

The two-copy descent relation chooses labels at each fork and a copy per leaf. A minimum exists, missing colours give a lower bound, one or two demanded colours attain it, and changing parents costs at most two extra.

- [Lineages](../lean/CoverTransfer/Lineages.lean) includes `introduced`, `inheritSet`, `bestPrice`, `priceLower`, `newParents`, `twoStatePrice`.

### `thm:simplex`

At one leaf the parent pair price equals the minimum attachment cost. For an arbitrary upper cost, the summed parental price is the least switching score over parent choices and reticulation states at fixed upper labels.

- [Simplex](../lean/CoverTransfer/Simplex.lean) includes `directLeaf`, `parentalSwitch`.

### `lem:observed`

Separate state maps on the two copies can change an unobserved parent without increasing cost.

- [Lineages](../lean/CoverTransfer/Lineages.lean) includes `colourMap`, `parentSupport`.

### `lem:large`

On the upper tree, soft clauses equal the retained full costs and bound every compatible completion produced by the construction. Omitted prices pay at least one each and change by at most two each. Pinning both parents makes them constant.

- [Roots](../lean/CoverTransfer/Roots.lean) includes `fullLight`, `simplifyPartial`, `simplifyFull`, `limitComplex`, `keepParents`, `compareParents`.

### `thm:parental`

The menu size is at most sixteen to the power of the parental score. A feasible upper assignment gives a branch whose optimum recovers a feasible total. A light-objective ratio of at least three transfers to the full score.

- [Roots](../lean/CoverTransfer/Roots.lean) includes `parentalRatio`.
- [Parental](../lean/CoverTransfer/Parental.lean) includes `menuBound`, `parentalProjection`, `parentalBranch`.

### `thm:likelihood`

Joint weight ratios follow from score differences. The finite marginal sum lies between one maximum summand and the number of terms times that summand. The strict separation bound assumes the stated integer weight, extension sets and cost bounds.

- [Likelihood](../lean/CoverTransfer/Likelihood.lean) includes `jointRatio`, `summedLikelihood`, `likelihoodGap`.

## Terminal preferences

### `lem:truncate`

The truncated doubled vector is a distribution. Initial segments gain exactly the capped doubled mass and total variation grows by at most two.

- [Truncate](../lean/CoverTransfer/Truncate.lean) includes `truncateExists`, `prefixMass`, `doubleVariation`.

### `lem:tree`

The leaf message has oscillation at most one. Edge elimination and restoration on a finite ranked forest give an integral labelling below the expected unary cost plus total variation.

- [TreeBound](../lean/CoverTransfer/TreeBound.lean) includes `leafMessage`, `forestLabelling`.

### `lem:orientation`

Choosing the more favourable endpoint and applying truncation gives the forest bound. Point masses reproduce the integral cost. A minimizing distribution is an input to the ratio statement.

- [Nested](../lean/CoverTransfer/Nested.lean) includes `orientDemand`, `orientForest`, `integralCost`, `nestedDouble`.

### `thm:nested`

An integer terminal tree table reduces to its base and a preference indicator. The optimal fractional bound gives a switching with twice-optimal cost less the total base. Recognizing a nested subfamily and enumerating exceptions are paper steps.

- [Twigs](../lean/CoverTransfer/Twigs.lean) includes `rootTable`, `fixedTreeCost`, `twigRatio`.

## Covers, orchard colour tests and repairs

### `lem:cover`

Private and missing-route charges yield a patched cover. The trace score has least value twice the minimum cover cardinality. The supplier bit may occur anywhere on its word.

- [Recovery](../lean/CoverTransfer/Recovery.lean) includes `privateCost`, `missingCost`, `noPort`, `patch`, `coverTrace`.
- [Layers](../lean/CoverTransfer/Layers.lean) includes `minimumTrace`, `transfer`.

### `lem:graph`

The ordered-pair graph decoder and factor transfer use the charging inequality as a premise. The parameter lemma chooses a fixed integer gap parameter for factors below two.

- [Main](../lean/CoverTransfer/Main.lean) includes `recover_covers`, `recover_card_bound`, `recover_budget`, `exact_optimum_from_charges`, `fixed_factor_transfers`, `gap_parameter`.

### `lem:word`

Ordered port positions give a legal trace. Optimizing the selected routes at fixed port labels gives precisely the misses plus adjacent changes. Zero excess is equivalent to a proper colouring.

- [Layers](../lean/CoverTransfer/Layers.lean) includes `extract`.
- [Optimum](../lean/CoverTransfer/Optimum.lean) includes `validOrder`, `optimizeRoute`, `exactEnergy`, `energyZero`.

### `lem:round`

An incidence degree cap bounds the error of first-bit rounding. The linear threshold takes the colouring gap and size hypotheses explicitly.

- [Linear](../lean/CoverTransfer/Linear.lean) includes `portTest`, `degreeBound`, `chargeErrors`, `linearGap`.
- [Boundary](../lean/CoverTransfer/Boundary.lean) includes `boundedLoss`.

### `lem:repeat`

Each uncolourable layer costs at least one. The repeated threshold uses the hypothesis that the layer bills fit under the total cost.

- [Layers](../lean/CoverTransfer/Layers.lean) includes `feasible`, `repeatGap`, `layerTest`.

### `lem:encode`

Literal pairs, a complementary anchor convention and clause triples give an exact decision reduction to zero word energy.

- [Colour](../lean/CoverTransfer/Colour.lean) includes `pairTest`, `tripleTest`, `clause`, `normalize`, `polarity`, `testLaw`, `encode`.
- [Boundary](../lean/CoverTransfer/Boundary.lean) includes `decision`.

### `lem:repair`

Local subdivision inequalities include inactive incoming reticulation arcs. Pendant components require the observed alphabet charge and a recolouring attains it.

- [Repair](../lean/CoverTransfer/Repair.lean) includes `suppressArc`, `repairFees`, `colourBudget`, `paletteCharge`, `bundleIdentity`.

### `lem:conditional`

Only the conditional consequences of a supplied factor-two solver are asserted. The numerical estimates use the indicated lift, projection and comparison inequalities.

- [Boundary](../lean/CoverTransfer/Boundary.lean) includes `augmented`, `labelled`, `oneRun`.
