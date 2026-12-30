# Formalization map

The [manuscript](paper.pdf) uses the labels in the [statement table](theorem-map.tsv). The [Challenge](../lean/palomar/AugistLikelihood/Challenge.lean) imports definitions only. The [Solution](../lean/palomar/AugistLikelihood/Solution.lean) uses the [proof library](../lean/AugistLikelihood/Main.lean). Target names below belong to `AugistLikelihoodChallenge`. Proof declarations belong to `AugistLikelihood`. The [proof routes](paper_routes.tsv) list references to other numbered results.

## Mathematical objects

* [CountDefs](../lean/AugistLikelihood/CountDefs.lean) represents a polynomial as a list of exponent and rational coefficient pairs. Duplicate exponents are permitted. The integral recurrence and polynomial evaluation agree, including the absorbing states.
* [HistoryDefs](../lean/AugistLikelihood/HistoryDefs.lean) uses finite sets of gene nodes, a partial parent map, and a population tree with initial configurations at the tips and child stem retentions at each split. A failed merge has zero payoff. The process acts on real payoffs, so independence at a species split is expressed by nested expectations. The table recursion sums their product over configurations. [TripletDefs](../lean/AugistLikelihood/TripletDefs.lean) instantiates the merge process with a specified gene cherry.
* [Defs](../lean/AugistLikelihood/Defs.lean) gives normalized score vectors, distinct maximizing topology labels and tie weights. [DrawDefs](../lean/AugistLikelihood/DrawDefs.lean) includes the additional failure outcome, arbitrary nonnegative continuations, finite weighted rows and independent draws. The locus list uses a common finite index type, allowing padding with zero weights. The proof of minimality distinguishes candidates before projecting to topology labels.
* [CouplingDefs](../lean/AugistLikelihood/CouplingDefs.lean) encodes admissible laws by feature expectations. Locus marginal constraints correspond to choice indicators. The finite triplet vote calculation uses Boolean draws at each position. The layer construction gives a witness at every frequency allowed by the pointwise bounds.

## Scope

The likelihood interpretation uses the multispecies coalescent waiting-time and pair laws and the given labelled trees. The formal calculation starts with the first-event recurrence and the partial sibling map. The tree inputs have their intended meaning when initial leaf sets are disjoint and the map names their actual gene parents. The proofs cover the finite kernel and the resampling law. The Python and Mesquite implementations and the conversion of biological inputs to these mathematical data have separate executable checks. The optimization theorem certifies feasible witnesses and matching envelopes without assuming any particular optimizer.

## Correspondence

| Paper label | Target | Proof module | Content |
|---|---|---|---|
| `thm:integral` | `deathTransitionIntegral` | [Integral](../lean/AugistLikelihood/Integral.lean) | Integrating the first event of a pure death process. |
| `lem:bounds` | `termBounds` | [Counts](../lean/AugistLikelihood/Counts.lean) | Bounds on every exponent of a count polynomial. |
| `thm:recursion` | `countRecursion` | [Counts](../lean/AugistLikelihood/Counts.lean) | The polynomial realizes the first-event recurrence at every positive count. |
| `lem:diagonal` | `countDiagonal` | [Counts](../lean/AugistLikelihood/Counts.lean) | The no-event term, including an empty population. |
| `thm:rational` | `countRational` | [Counts](../lean/AugistLikelihood/Counts.lean) | Rational retentions give rational count masses. |
| `thm:stochastic` | `countStochastic` | [Endpoint](../lean/AugistLikelihood/Endpoint.lean) | Each count row is a probability law, including both retention endpoints. |
| `thm:rootcount` | `rootCount` | [Endpoint](../lean/AugistLikelihood/Endpoint.lean) | Every nonempty configuration leaves a single lineage at zero retention. |
| `lem:factor` | `branchConfigurationMass` | [History](../lean/AugistLikelihood/History.lean) | Separation of the event count from conditional path weights. |
| `lem:merge` | `mergeCard` | [History](../lean/AugistLikelihood/History.lean) | A surviving pair choice reduces the configuration size by one. |
| `lem:layers` | `pathCard` | [History](../lean/AugistLikelihood/History.lean) | Surviving histories occupy the count layer prescribed by the number of events. |
| `lem:pathrange` | `pathRange` | [History](../lean/AugistLikelihood/History.lean) | Uniform transfer over all pairs preserves the unit interval for payoffs. |
| `lem:expansion` | `pathExpansion` | [History](../lean/AugistLikelihood/History.lean) | The path expectation is the integral against the compatible history masses. |
| `thm:history` | `forwardHistory` | [History](../lean/AugistLikelihood/History.lean) | Forward transfer sums all compatible histories exactly. |
| `thm:branch` | `branchValue` | [Species](../lean/AugistLikelihood/Species.lean) | A branch transition is the count mass times the matching layer of histories. |
| `lem:root` | `rootHistory` | [Species](../lean/AugistLikelihood/Species.lean) | The ancestral population uses only the compatible history factor. |
| `lem:branchrange` | `branchRange` | [Species](../lean/AugistLikelihood/Species.lean) | The mixture over event counts is a subprobability kernel. |
| `thm:range` | `geneRange` | [Species](../lean/AugistLikelihood/Species.lean) | The rooted topology score is in the probability interval. |
| `lem:dual` | `branchExpansion` | [Species](../lean/AugistLikelihood/Species.lean) | The branch table integrates every continuation function. |
| `thm:species` | `speciesTable` | [Species](../lean/AugistLikelihood/Species.lean) | The dynamic table agrees with independent draws in the descendant populations. |
| `thm:kernel` | `speciesRoot` | [Species](../lean/AugistLikelihood/Species.lean) | The root sum computes the score of the full compatible merge process. |
| `thm:gene` | `topologyRational` | [Rational](../lean/AugistLikelihood/Rational.lean) | Rationality of the rooted gene topology likelihood for rational retentions. |
| `thm:triplet` | `tripletScore` | [Triplet](../lean/AugistLikelihood/Triplet.lean) | Evaluation of a matching and a discordant rooted triplet from the same merge process. |
| `thm:projective` | `normalizeProduct` | [Projective](../lean/AugistLikelihood/Projective.lean) | Normalization commutes with pointwise multiplication up to the final scaling. |
| `lem:winners` | `scaleWinners` | [Projective](../lean/AugistLikelihood/Projective.lean) | Normalization preserves feasibility and the distinct maximizing labels. |
| `lem:ties` | `topologyTieMass` | [Projective](../lean/AugistLikelihood/Projective.lean) | Distinct maximizing topologies receive unit total tie weight. |
| `thm:minimal` | `minimalState` | [Minimal](../lean/AugistLikelihood/Minimal.lean) | Projective equality characterizes all future panel decisions including feasibility. |
| `lem:regroup` | `expectRegroup` | [Convolution](../lean/AugistLikelihood/Convolution.lean) | Grouping preserves expectations after normalization. |
| `lem:combine` | `expectProduct` | [Convolution](../lean/AugistLikelihood/Convolution.lean) | Convolution integrates over the product of the grouped supports. |
| `thm:grouped` | `groupedReplicateLaw` | [Convolution](../lean/AugistLikelihood/Convolution.lean) | The normalized product has the same masses with either per-locus representation. |
| `thm:resample` | `replicateLaw` | [Convolution](../lean/AugistLikelihood/Convolution.lean) | All finite independent draws with regrouping after every locus. |
| `lem:unit` | `replicateMass` | [Convolution](../lean/AugistLikelihood/Convolution.lean) | The compact score distribution has unit mass and nonnegative expectations. |
| `lem:reported` | `reportedMass` | [Winner](../lean/AugistLikelihood/Winner.lean) | The additional feasibility outcome completes the conditional law. |
| `thm:decision` | `winnerLaw` | [Winner](../lean/AugistLikelihood/Winner.lean) | The compact algorithm recovers every tie-adjusted topology frequency and zero mass. |
| `thm:unit` | `winnerMass` | [Winner](../lean/AugistLikelihood/Winner.lean) | The unconditional winner law is a probability law. |
| `thm:majority` | `majorityCompatible` | [Winner](../lean/AugistLikelihood/Winner.lean) | Events with disjoint sets of outcomes cannot both have strict majority. |
| `lem:bayes` | `interimIdentity` | [Winner](../lean/AugistLikelihood/Winner.lean) | Interim-prior reweighting with shared conditional data likelihoods. |
| `lem:mix` | `admissibleMixture` | [Coupling](../lean/AugistLikelihood/Coupling.lean) | Interpolation of joint laws with fixed marginal constraints. |
| `thm:interval` | `attainedInterval` | [Coupling](../lean/AugistLikelihood/Coupling.lean) | Every finite feasible block model has an attained interval of expectations. |
| `thm:dual` | `dualBounds` | [Coupling](../lean/AugistLikelihood/Coupling.lean) | Additive lower and upper envelopes certify the extrema when attained. |
| `thm:vote` | `majorityVote` | [Votes](../lean/AugistLikelihood/Votes.lean) | The shared positive internal length makes the triplet choice a strict majority vote. |
| `prop:coupled` | `coupledMarginals` | [Votes](../lean/AugistLikelihood/Votes.lean) | Two explicit laws have identical marginals and different winner probabilities. |
| `prop:independent` | `independentMajority` | [Votes](../lean/AugistLikelihood/Votes.lean) | Independent loci give the cubic majority probability. |
| `lem:layersharp` | `layerWitness` | [Votes](../lean/AugistLikelihood/Votes.lean) | A joint law realizing any permitted winner frequency. |
| `thm:sharp` | `sharpMajority` | [Votes](../lean/AugistLikelihood/Votes.lean) | The full attainable interval for equally distributed triplet votes. |
