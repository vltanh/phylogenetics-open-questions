# Statement and proof correspondence

Lean uses oriented nontrivial split systems. It proves quartet resolution, recovery and decision bounds with exact and adversarial replies, the stack criterion, the pendant-triple construction and randomized lower bound, survivor counts, score margins, locus concentration and confidence screening. Runtime accounting, scaffold contraction, JC69 matrix estimates, software and simulation results are interpreted in the paper. The SVD application assumes the population score gap.

| Paper | Library | Declaration |
|---|---|---|
| Section 1 | [Maximal](../lean/SparseQuest/Maximal.lean) | `compatibleCard` |
| Section 1 | [Maximal](../lean/SparseQuest/Maximal.lean) | `binaryMaximal` |
| Section 1 | [Cross](../lean/SparseQuest/Cross.lean) | `cross_conflict` |
| Section 1 | [Witness](../lean/SparseQuest/Witness.lean) | `compatible_restrictions` |
| Section 1 | [Witness](../lean/SparseQuest/Witness.lean) | `anchorWitness` |
| Section 1 | [Resolution](../lean/SparseQuest/Resolution.lean) | `anchoredResolution` |
| Section 1 | [Total](../lean/SparseQuest/Total.lean) | `totalResolution` |
| Theorem 1 | [Adaptive](../lean/SparseQuest/Adaptive.lean) | `exactAdaptive` |
| Theorem 2 | [Stream](../lean/SparseQuest/Stream.lean) | `streamStack` |
| Theorem 2 | [Stream](../lean/SparseQuest/Stream.lean) | `streamConflict` |
| Theorem 2 | [Stream](../lean/SparseQuest/Stream.lean) | `streamTop` |
| Theorem 2 | [StreamRecovery](../lean/SparseQuest/StreamRecovery.lean) | `streamLoses` |
| Theorem 2 | [StreamRecovery](../lean/SparseQuest/StreamRecovery.lean) | `streamInvariant` |
| Theorem 2 | [StreamRecovery](../lean/SparseQuest/StreamRecovery.lean) | `streamExists` |
| Theorem 2 | [StreamRecovery](../lean/SparseQuest/StreamRecovery.lean) | `streamRecovery` |
| Proposition 3 | [Lower](../lean/SparseQuest/Lower.lean) | `transcriptCount` |
| Proposition 3 | [Lower](../lean/SparseQuest/Lower.lean) | `deterministicLower` |
| Proposition 3 | [Lower](../lean/SparseQuest/Lower.lean) | `randomizedLower` |
| Proposition 3 | [Gadget](../lean/SparseQuest/Gadget.lean) | `gadget` |
| Theorem 5 | [Margin](../lean/SparseQuest/Margin.lean) | `transversalGap` |
| Theorem 5 | [Margin](../lean/SparseQuest/Margin.lean) | `transversalMargin` |
| Theorem 4 | [Active](../lean/SparseQuest/Active.lean) | `activeBound` |
| Theorem 4 | [Posterior](../lean/SparseQuest/Posterior.lean) | `posteriorMembership` |
| Theorem 4 | [Posterior](../lean/SparseQuest/Posterior.lean) | `posteriorBound` |
| Theorem 4 | [Ternary](../lean/SparseQuest/Ternary.lean) | `feasibleBound` |
| Theorem 4 | [Ternary](../lean/SparseQuest/Ternary.lean) | `ternaryBound` |
| Theorem 4 | [Minimax](../lean/SparseQuest/Minimax.lean) | `depthZero` |
| Theorem 4 | [Minimax](../lean/SparseQuest/Minimax.lean) | `minimaxStep` |
| Theorem 4 | [Minimax](../lean/SparseQuest/Minimax.lean) | `informativeRoot` |
| Theorem 6 and Section 5 | [Confidence](../lean/SparseQuest/Confidence.lean) | `firstError` |
| Theorem 6 and Section 5 | [Confidence](../lean/SparseQuest/Confidence.lean) | `confidenceContains` |
| Theorem 6 and Section 5 | [Confidence](../lean/SparseQuest/Confidence.lean) | `confidenceSingleton` |
| Theorem 6 and Section 5 | [Confidence](../lean/SparseQuest/Confidence.lean) | `scoreLipschitz` |
| Theorem 6 and Section 5 | [Confidence](../lean/SparseQuest/Confidence.lean) | `weightedHoeffding` |
| Theorem 6 and Section 5 | [Confidence](../lean/SparseQuest/Confidence.lean) | `patternTail` |
| Theorem 6 and Section 5 | [Confidence](../lean/SparseQuest/Confidence.lean) | `sitePath` |
| Section 5 | [Screen](../lean/SparseQuest/Screen.lean) | `filterEquivalent` |
| Section 5 | [Screen](../lean/SparseQuest/Screen.lean) | `mandatoryCertified` |
| Theorem 7 | [Witness](../lean/SparseQuest/Witness.lean) | `manyWitnesses` |
| Theorem 7 | [Faults](../lean/SparseQuest/Faults.lean) | `faultProgress` |
| Theorem 7 | [Faults](../lean/SparseQuest/Faults.lean) | `faultBudget` |
| Theorem 7 | [Faults](../lean/SparseQuest/Faults.lean) | `faultRecovery` |
| Theorem 7 | [Faults](../lean/SparseQuest/Faults.lean) | `faultPlan` |
| Theorem 7 | [Faults](../lean/SparseQuest/Faults.lean) | `fixedFaultPlan` |
| Theorem 7 | [Faults](../lean/SparseQuest/Faults.lean) | `universalFaultPlan` |
| Theorem 8 | [FaultLower](../lean/SparseQuest/FaultLower.lean) | `adaptiveFaultLower` |
| Theorem 8 | [FaultLower](../lean/SparseQuest/FaultLower.lean) | `fixedFaultLower` |
| Theorem 8 | [FaultLower](../lean/SparseQuest/FaultLower.lean) | `sharedTable` |
| Theorem 8 | [FaultLower](../lean/SparseQuest/FaultLower.lean) | `adaptiveDistance` |
| Theorem 8 | [Gadget](../lean/SparseQuest/Gadget.lean) | `faultGadget` |
| Theorem 8 | [Sharp](../lean/SparseQuest/Sharp.lean) | `sharpFaultPlans` |

## From trees to systems

Each split is its side excluding the anchor. Binary systems are pairwise compatible families of valid splits of size $n-3$. In `anchoredResolution`, suppose the support consists of the anchor and leaves $a,b,c$ with no resolution. Join $a,b$ to the union of all clusters meeting either and missing $c$. A cluster crossing this union must meet $a$ or $b$ and contain $c$, hence both $a,b$ by the unresolved assumption. Nesting then forces it to contain the union. Thus the union is compatible and maximality makes it a resolving split. For supports without the anchor, `totalResolution` uses the anchored result on each triple. An unresolved four-set would give incompatible restrictions of size three.

## Selecting queries

`Trace` screens the entire pool. `PairTrace` screens the chosen pair. `streamRecovery` bounds even repeated probes and gives strict victory on deduplicated answers. `streamStack` identifies the first live side and `streamTop` tests compatibility. These are properties of mathematical traces and ordered stacks. The Python implementation and its operation count are separate from Lean.

`gadget` supplies the size and label hypotheses of `deterministicLower` and `randomizedLower`. Its taxa are the anchor, its sister, the spine tip and the indexed triples. Random coins have an arbitrary probability law with measurable success events. A procedure that stops early can pad its transcript.

`Solvable` quantifies over decision trees with a hard depth cap. `minimaxStep` composes solutions for the nonempty cells and `informativeRoot` removes constant first questions at minimum depth. `posteriorBound` gives the powerset bound $4^k$ from the varying splits. `ternaryBound` gives $3^k$ by grouping union codes relative to a feasible tree. The independent cherries attain the bound by leaving each bit free or fixing its value. The exhaustive tests compare all supports with representatives around unresolved scaffold vertices.

## Scoring

`transversalGap` counts distinct supports, errors and omissions. `scoreLipschitz` treats distance to a set after an isometry. For SVDquartets the isometry is a permutation of the site-pattern coordinates and the set consists of matrices of rank at most ten. `sitePath` uses a real-valued score, independent bounded locus contributions per coordinate, an empirical minimizer and a gap on the exact path. `filterEquivalent` characterizes the feasible survivors of a confidence set. `mandatoryCertified` assumes simultaneous coverage of the true resolutions. The practical quality of the pool and the population separation hypothesis require separate evidence.

## Adversarial replies

[Design](../lean/SparseQuest/Design.lean) represents an erasure by `none` and a received label by `some`. The recursive predicate `Plan.resilient` requires the correct leaf for every sequence of replies within the remaining error and erasure allowances. A substitution may supply any label. `Plan.fresh` removes the queried support from the available set on every branch, and `Plan.fixed` requires a common list regardless of replies.

In `FaultTrace` the history runs backwards and `live` recomputes each split's number of contradictions from the received labels. Counts are monotone, so discarding a split after $e+1$ contradictions gives the same survivors. `faultProgress` uses distinct witnesses to prevent a stalled conflict. `faultBudget` charges each correct reply to a split outside the target. `faultRecovery` gives equality of the terminal survivors with the target and strict victory over every other feasible tree. The plan theorems quantify over all feasible targets with a common label function displaying their quartet resolutions.

`sharedTable` constructs an ambiguous table for any pair at Hamming distance at most $2e+z$. Running a fresh decision tree on that table yields the adaptive distance requirement. The depth lower bound allows repeated questions and uses a base target with alternatives whose disagreement sets are disjoint. `sharpFaultPlans` applies the lower bounds to the pendant triples and embeds the plans on the selected supports in the full domain of four-sets. Thus the cap, the fixed length and the feasibility threshold refer to the same split pool.
