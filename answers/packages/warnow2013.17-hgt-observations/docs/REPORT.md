# Proof correspondence

The [paper](paper.pdf) and [TeX](paper.tex) distinguish the small-rate contraction method from identification with shared substitution rates. The [Challenge](../lean/palomar/TransferObservations/Challenge.lean) declares the statements. The [Solution](../lean/palomar/TransferObservations/Solution.lean) uses the proof library through [Main](../lean/TransferObservations/Main.lean).

## Lemma 1 and Theorem 2

[Model](../lean/TransferObservations/Model.lean) represents an unrooted binary tree as a maximal compatible family of positive splits oriented away from an anchor. For each ordering of a quartet, [Index](../lean/TransferObservations/Index.lean) computes the contrast by summing the weights separating its designated pairs. For a true split there is a quartet with only that separating edge. For a false split maximality supplies a crossing split whose transversal has contrast zero. The targets are `indexExact`, `indexPerturbation` and `retainLong`. The candidate tree must contain the long true edges. The paper invokes the published neighbor-joining edge radius for this input.

## Theorem 3

[Rates](../lean/TransferObservations/Rates.lean) proves `jcClose` using logarithm inequalities. [Concentration](../lean/TransferObservations/Concentration.lean) proves `siteNoise` and `jcNoise` for a finite family of comparisons. Independence is within each site series. An inadmissible logarithm counts as an error. The manuscript derives the uniform fidelity floor, conditions on the histories, accounts for repairs on bad loci and uses the published species-tree algorithm. See the [sources](PRIOR_WORK.md) for the unrooted interpretation.

## Theorem 4

[Gene](../lean/TransferObservations/Gene.lean) proves `firstTransfer` for the ordered terminal events in Model. After the first merge, both labels stay together and their clade persists. Every two-leaf clade gives the same quartet, even when older events move an ancestral lineage to an empty slot. The final merge in Model uses a balanced representative for the vertical split. On an arbitrary dated quartet the cherry argument is independent of the older binary resolution. The empty list returns the vertical split.

[Rates](../lean/TransferObservations/Rates.lean) proves `attainable` and `thresholds` for the no-event probability strictly between zero and one. The competing Poisson clocks, conversion to intensity, classification lower bounds and majority and plurality consequences are manuscript arguments.

## Theorem 5

`eventWidth` in Concentration bounds the elapsed time between hits of a mismatch interval given the rate and diameter inequalities. The most recent transfer determines a pair of descendant leaves. The manuscript supplies the distance slope for this pair, integrates the type-specific time densities and derives the atom and ball-probability bounds. `siteNoise` supplies the per-locus estimate.

[Support](../lean/TransferObservations/Support.lean) defines the validation vote. In [Selection](../lean/TransferObservations/Selection.lean), `supportGap` derives the mean difference between the votes for a distant proposal and an accurate one. `selectClose` bounds the probability of a distant proposal tying or beating the accurate one on independent validation data. It assumes a fixed proposal list containing such an accurate pilot, a lower bound on the atom, a noise bound and an upper bound on the mass of the distant balls. Conditioning on the pilots, the probability of finding one, tree recovery from the selected distance matrix and consistency are manuscript steps.

## Replay

The [audit](../lean/scripts/Audit.lean) applies `collectAxioms` to the library and Solution, including auxiliary declarations. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Only Challenge contains benchmark placeholders. The [executable checks](../checks/verify.py) cover exact split calculations, transfer histories, quartet mixtures, interval boundaries and validation samples. They do not simulate the general Poisson process.
