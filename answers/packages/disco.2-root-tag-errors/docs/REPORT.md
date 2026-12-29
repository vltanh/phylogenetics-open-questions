# Statement and proof correspondence

Lean proves the quartet margin, sample bounds, almost sure comparison and score transfer, the arbitrary-root pruning invariant for Algorithm 1, mark bounds under conditional hazards and moment assumptions, internode bias and concentration, and the likelihood comparison under mask separation. The paper supplies the process construction, site-model separation examples, biological interpretation of masks, tree search arguments and counterexamples.

| Paper | Library | Declaration |
|---|---|---|
| Lemma 3 | [Reroot](../lean/DiscoErrors/Reroot.lean) | `finalCover` |
| Lemma 3 | [Reroot](../lean/DiscoErrors/Reroot.lean) | `noLossRooting` |
| Theorem 1 | [Raw](../lean/DiscoErrors/Raw.lean) | `rawMargin` |
| Theorem 1 | [Raw](../lean/DiscoErrors/Raw.lean) | `rawTail` |
| Theorem 4 | [Raw](../lean/DiscoErrors/Raw.lean) | `smallLossMargin` |
| Theorem 5 | [Raw](../lean/DiscoErrors/Raw.lean) | `internodeTransfer` |
| Theorem 2 | [Normalized](../lean/DiscoErrors/Normalized.lean) | `normalizedTail` |
| Theorem 1 | [Variance](../lean/DiscoErrors/Variance.lean) | `rawVariance` |
| Theorem 4 | [Marks](../lean/DiscoErrors/Marks.lean) | `mark_budget` |
| Theorem 4 | [Marks](../lean/DiscoErrors/Marks.lean) | `conditional_mark` |
| Theorem 4 | [Marks](../lean/DiscoErrors/Marks.lean) | `mark_probability` |
| Theorem 5 | [Distance](../lean/DiscoErrors/Distance.lean) | `internodeSharp` |
| Theorem 5 | [Distance](../lean/DiscoErrors/Distance.lean) | `internodePopulation` |
| Theorem 5 | [Distance](../lean/DiscoErrors/Distance.lean) | `internodeConcentration` |
| Theorems 1 and 2 | [Recovery](../lean/DiscoErrors/Recovery.lean) | `iidContrasts` |
| Theorems 1 and 2 | [Recovery](../lean/DiscoErrors/Recovery.lean) | `uniqueScore` |
| Section 5 | [Recovery](../lean/DiscoErrors/Recovery.lean) | `cleanBias` |
| Theorem 6 | [Concat](../lean/DiscoErrors/Concat.lean) | `concatTransfer` |
| Theorem 6 | [Concat](../lean/DiscoErrors/Concat.lean) | `concatPinsker` |
| Theorem 6 | [Concat](../lean/DiscoErrors/Concat.lean) | `concatSeparation` |

## Family contrasts

`rawMargin` applies to a single rival. In Theorem 1 the common lower contrast equals the correct count on good families and the negative copy bound on bad ones. Apply `rawTail` or its almost sure variant `rawTail_ae` to that lower contrast, or `rawVariance` under a second moment bound. `normalizedTail` treats the ternary lower contrast, including zero error probability. `iidContrasts` uses pairwise independence across families for each lower bound. `uniqueScore` uses the fact that distinct binary trees differ on some quartet. The paper justifies this interpretation, the search-space condition, union bounds and sharpness mixtures.

## Arbitrary roots

`Model` defines rooted binary trees and `NoLoss` by recursion on true duplications and speciations. `Certificate` preserves single-copy quartet display on restrictions and rotations. `Reduce` tracks the active component and completed outputs. `Path` proves that child swaps and root-edge moves preserve the ancestor path description. `Reroot` gives full support for the retained tree and quartet correctness on each output. `process` compares retained sizes and detaches the left child on ties. The manuscript derives equivalence on no-loss input under appropriate child swaps and gives the genealogical argument for the site model.

`mark_probability` uses the conditional mark law and the tip moment bounds derived in Section 4. The weight is measurable with respect to the duplication genealogy. `smallLossMargin` is the linear homogeneous consequence. The manuscript applies the same split of the integral with the exponential bound and identifies which family events supply the required splits.

## Distances and likelihood

`internodePopulation` derives the common-mass bound from integrable random variables. `internodeSharp` works on the expected counts and sums. `internodeTransfer` treats an alternative centered error assumption. `internodeConcentration` includes failure of the denominator test. `cleanBias` gives the no-event bias used with the BME radius. The radius, addition-order argument and failure constructions are in Section 5.

`concatSeparation` uses a set of masks whose site laws are separated in total absolute difference. `concatTransfer` takes the clean pattern weights, the empirical pattern counts per family, the likelihood gap and a bound on total excess mass. Its parameter `v` is `B + v` in Theorem 6. Section 6 supplies the mask reduction, sampling argument and examples of separating site models. The proof concerns the global score and makes no assertion about convergence of a particular search program.
