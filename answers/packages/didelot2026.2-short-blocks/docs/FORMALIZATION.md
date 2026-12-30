# Formalization map

The [manuscript](paper.pdf) and [statement table](theorem-map.tsv) use the same labels. The [Challenge](../lean/palomar/ThreeStateBlocks/Challenge.lean) imports definitions. The [Solution](../lean/palomar/ThreeStateBlocks/Solution.lean) applies the [proof library](../lean/ThreeStateBlocks/Main.lean). The exported declarations have namespace `ThreeStateBlocksDraft`. The proofs have namespace `ThreeStateBlocks`. A result with several clauses may have several targets under one label. The [numbered proof references](paper_routes.tsv) correspond to dependencies between these groups.

## Mathematical objects

* [ModelDefs](../lean/ThreeStateBlocks/ModelDefs.lean) gives the rational star, word likelihood, conditional moment rows and covariance. [Defs](../lean/ThreeStateBlocks/Defs.lean) gives their field-valued counterparts. The rational statements specialize the same formulas. For example, `five_symbols_identify` uses a centre or sign anchor and bounds. The stronger result `fiveIdentify` applies with neither anchor and allows a vanishing contrast.
* `Params.interior` constrains entry, exit and class weight. `active` adds strict satellite order. `separated` requires this order and a nonzero first mode. Emission bounds enter probabilistic conclusions where needed. Some identities are algebraic and remain true outside the probability domain. Word products include the last transition even for the unrestricted smaller kernel in the rank bound.
* `observe` uses a list of optional numbers. A blank skips a bit. A number gives the centring constant at that site. `Same4` and `Same5` compare finite lists of moments. The [reduced coordinates](../lean/ThreeStateBlocks/ReducedDefs.lean) encode conditional products under a binary representation.
* [SourceDefs](../lean/ThreeStateBlocks/SourceDefs.lean) gives the real-valued source transformation, the probability of a specified letter at the second endpoint and the update for match runs. [OriginDefs](../lean/ThreeStateBlocks/OriginDefs.lean) distinguishes class from origin and defines the feasible set for independent calibration bands.

## Scope

The word-law results concern finite sums, with the hidden Markov factorization specified in the definitions. The likelihood assumes fixed reconstructed rows. The formal source transformation uses positive length, rate ratio and length parameter. It excludes the zero-rate bypass in the software. The posterior contrast assumes a known entry and given nonnegative class likelihoods. Empirical calibration, numerical code, biological interpretation and model adequacy are outside these statements.

## Correspondence

| Paper label | Target | Proof module | Content |
|---|---|---|---|
| `thm:stationary` | `forkRows` | [Fork](../lean/ThreeStateBlocks/Fork.lean) | The proposed transition rows and their lumped masses. |
| `thm:stationary` | `forkDet` | [Fork](../lean/ThreeStateBlocks/Fork.lean) | The two nonconstant eigenvalues give the transition determinant. |
| `thm:stationary` | `stationaryFork` | [Fork](../lean/ThreeStateBlocks/Fork.lean) | The interior chain is stochastic with a positive reversible stationary law. |
| `thm:stationary` | `stationary_and_lumping` | [Rational](../lean/ThreeStateBlocks/Rational.lean) | Rational stationary and lumped probabilities. |
| `thm:projection` | `projectWord` | [Fork](../lean/ThreeStateBlocks/Fork.lean) | Equal satellite emissions project the forward likelihood for every initial row. |
| `thm:projection` | `equalEmissions` | [Fork](../lean/ThreeStateBlocks/Fork.lean) | Exact stationary likelihood collapse for equal satellite emissions. |
| `thm:projection` | `collapse_equal_emissions` | [Rational](../lean/ThreeStateBlocks/Rational.lean) | Rational word probabilities with equal import means. |
| `lem:source` | `increasing` | [Source](../lean/ThreeStateBlocks/Source.lean) | Class mismatch probability increases strictly and has an explicit inverse. |
| `lem:source` | `sourceValidity` | [Source](../lean/ThreeStateBlocks/Source.lean) | The source parameters produce interior transitions and ordered satellite probabilities. |
| `thm:realize` | `decodeSource` | [Source](../lean/ThreeStateBlocks/Source.lean) | Positive branch length and rate give a unique source parameter vector. |
| `thm:realize` | `realize` | [Source](../lean/ThreeStateBlocks/Source.lean) | Every active fork below the saturation limit with positive centre mean is a source model. |
| `thm:letter` | `runKernel` | [Endpoint](../lean/ThreeStateBlocks/Endpoint.lean) | A grouped match run followed by a retained site equals the sitewise endpoint update. |
| `thm:letter` | `letterProbability` | [Endpoint](../lean/ThreeStateBlocks/Endpoint.lean) | A fixed endpoint word contributes one third of the mismatch mass at each differing site. |
| `thm:letter` | `nestedSource` | [Endpoint](../lean/ThreeStateBlocks/Endpoint.lean) | Equal import rates give exact equality of the stationary endpoint likelihoods. |
| `thm:letter` | `priorRatio` | [Endpoint](../lean/ThreeStateBlocks/Endpoint.lean) | The endpoint factor cancels in ratios of finite prior averages of a fixed word likelihood. |
| `thm:tag` | `tagStationary` | [Origin](../lean/ThreeStateBlocks/Origin.lean) | The tagged extension has stochastic rows and a reversible stationary probability. |
| `thm:tag` | `mergeTags` | [Origin](../lean/ThreeStateBlocks/Origin.lean) | Summing out a persistent origin tag leaves exactly the fork with the mixed entry probability. |
| `thm:tag` | `tagLikelihood` | [Origin](../lean/ThreeStateBlocks/Origin.lean) | For matching calibration, the stationary tagged and untagged laws agree at all lengths. |
| `thm:bounds` | `calibratedRate` | [Origin](../lean/ThreeStateBlocks/Origin.lean) | External calibration of distinct class propensities recovers the origin fraction. |
| `thm:bounds` | `anyFraction` | [Origin](../lean/ThreeStateBlocks/Origin.lean) | Unknown strictly ordered calibration admits every origin fraction at every word length. |
| `thm:bounds` | `calibrationBands` | [Calibration](../lean/ThreeStateBlocks/Calibration.lean) | Calibrations in independent closed bands attain the entire mixture interval. |
| `thm:bounds` | `originBounds` | [Calibration](../lean/ThreeStateBlocks/Calibration.lean) | Separated calibration bands give sharp lower and upper bounds on the fraction. |
| `thm:entry` | `posteriorContrast` | [Calibration](../lean/ThreeStateBlocks/Calibration.lean) | The direction of posterior change at an entry is determined by the class likelihood contrast. |
| `lem:interpolate` | `independentMoments` | [Interpolation](../lean/ThreeStateBlocks/Interpolation.lean) | Bilinear interpolation isolates each conditional mean pair. |
| `lem:interpolate` | `independentDistinct` | [Interpolation](../lean/ThreeStateBlocks/Interpolation.lean) | Nonsingular kernels preserve the variation required for interpolation. |
| `lem:interpolate` | `conditional_block_full_rank` | [Rational](../lean/ThreeStateBlocks/Rational.lean) | Linear independence of conditional rational moment rows. |
| `lem:interpolate` | `independentPairs` | [Interpolation](../lean/ThreeStateBlocks/Interpolation.lean) | Conditional pair probabilities are independent in either bit order. |
| `lem:interpolate` | `futurePairs` | [Blocks](../lean/ThreeStateBlocks/Blocks.lean) | The conditional block of the next two observations has rank three. |
| `lem:split` | `splitBlock` | [Blocks](../lean/ThreeStateBlocks/Blocks.lean) | Cut the likelihood at the middle hidden state, retaining the last transition. |
| `lem:split` | `rankBound` | [Blocks](../lean/ThreeStateBlocks/Blocks.lean) | The block rank never exceeds the hidden dimension. |
| `lem:factor` | `reverseKernel` | [Blocks](../lean/ThreeStateBlocks/Blocks.lean) | Stationary reversal preserves row sums and determinant. |
| `lem:factor` | `stationaryBlock` | [Blocks](../lean/ThreeStateBlocks/Blocks.lean) | The stationary block factors through reversed and forward conditional pairs. |
| `thm:rank` | `rankCriterion` | [Blocks](../lean/ThreeStateBlocks/Blocks.lean) | An exact sufficient criterion for rank three in terms of conditional mean pairs. |
| `thm:rank` | `rankDistinct` | [Blocks](../lean/ThreeStateBlocks/Blocks.lean) | Distinct means and nonsingularity force separation from every binary model. |
| `thm:rank` | `four_symbols_detect_order` | [Rational](../lean/ThreeStateBlocks/Rational.lean) | Comparison of the rational block ranks for three and two states. |
| `cor:fork` | `rankFork` | [ForkRank](../lean/ThreeStateBlocks/ForkRank.lean) | Distinct satellite means suffice even for a coincident centre mean. |
| `lem:observe` | `observable` | [Observe](../lean/ThreeStateBlocks/Observe.lean) | A fixed word law determines all shorter products of shifted or skipped bits. |
| `lem:observe` | `fromProbes` | [Observe](../lean/ThreeStateBlocks/Observe.lean) | Products of centred and skipped bits determine the entire word law. |
| `lem:frame` | `transitionFrame` | [Frame](../lean/ThreeStateBlocks/Frame.lean) | The transition acts diagonally and the stationary expectation selects the constant. |
| `lem:frame` | `productFrame` | [Frame](../lean/ThreeStateBlocks/Frame.lean) | Multiplication by the centred emission in the constant and contrast coordinates. |
| `thm:covariance` | `covarianceModes` | [Frame](../lean/ThreeStateBlocks/Frame.lean) | Hidden covariance at every lag, including the variance of the hidden mean at zero. |
| `thm:covariance` | `two_covariance_modes` | [Rational](../lean/ThreeStateBlocks/Rational.lean) | Positive-lag rational covariance as a sum of two geometric sequences. |
| `thm:covariance` | `pairedMoment` | [Moments](../lean/ThreeStateBlocks/Moments.lean) | Two observed bits at positive lag have covariance equal to the hidden covariance. |
| `thm:covariance` | `tripleMoment` | [Moments](../lean/ThreeStateBlocks/Moments.lean) | Centred triples separate the signed contrast from the satellite skew. |
| `thm:covariance` | `fourthMoment` | [Moments](../lean/ThreeStateBlocks/Moments.lean) | The consecutive centred fourth moment retains the missing mode when the centre equals the satellite mean. |
| `lem:stats` | `statsFour` | [Stats](../lean/ThreeStateBlocks/Stats.lean) | The short moment list is equivalent to the four-symbol law. |
| `lem:stats` | `statsFive` | [Stats](../lean/ThreeStateBlocks/Stats.lean) | Five observed bits supply the additional covariance and evenly spaced triple. |
| `thm:order` | `singularProjection` | [Singular](../lean/ThreeStateBlocks/Singular.lean) | At a singular transition the constant and satellite coordinates give an exact binary law. |
| `thm:order` | `singularBinary` | [Order](../lean/ThreeStateBlocks/Order.lean) | The singular projection uses valid probabilities within the emission range. |
| `thm:order` | `orderExact` | [Order](../lean/ThreeStateBlocks/Order.lean) | The interior binary boundary consists exactly of equal satellite means or singular transitions. |
| `cor:alias` | `singularAlias` | [Order](../lean/ThreeStateBlocks/Order.lean) | Two strictly ordered singular forks have the same law at every length. |
| `thm:mimic` | `reproduceTriple` | [Reduced](../lean/ThreeStateBlocks/Reduced.lean) | A binary law reproduces the three-symbol moments by matching a variance and a skew. |
| `thm:mimic` | `tripleRange` | [Mimic](../lean/ThreeStateBlocks/Mimic.lean) | A conditional mean square bounds both effective emission roots. |
| `thm:mimic` | `tripleMimic` | [Mimic](../lean/ThreeStateBlocks/Mimic.lean) | Every active fork with positive decreasing initial covariances admits a valid binary three-symbol match. |
| `thm:mimic` | `positiveMimic` | [Mimic](../lean/ThreeStateBlocks/Mimic.lean) | Nonnegative first mode ensures a binary match through three observations. |
| `cor:sharpfour` | `three_symbols_sharp` | [Rational](../lean/ThreeStateBlocks/Rational.lean) | A symmetric rational agreement through length three. |
| `cor:sharpfour` | `orderedSharp` | [Sharp](../lean/ThreeStateBlocks/Sharp.lean) | An ordered fork and a binary model agree through length three. |
| `lem:modes` | `zeroContrast` | [Modes](../lean/ThreeStateBlocks/Modes.lean) | Vanishing covariance determinant detects equality of the centre and satellite average. |
| `lem:modes` | `identifyModes` | [Modes](../lean/ThreeStateBlocks/Modes.lean) | The ordered roots, amplitudes and signed shift follow from the unbalanced moments. |
| `lem:flat` | `identifyBalanced` | [Invert](../lean/ThreeStateBlocks/Invert.lean) | When the first contrast vanishes the consecutive fourth moment identifies the other root. |
| `lem:inverse` | `identifyParams` | [Invert](../lean/ThreeStateBlocks/Invert.lean) | Recovery of the ordered satellite means and their mixing weight. |
| `thm:five` | `balancedFour` | [Invert](../lean/ThreeStateBlocks/Invert.lean) | Four symbols identify every separated model with zero centre contrast within the full separated family. |
| `thm:five` | `fiveIdentify` | [Invert](../lean/ThreeStateBlocks/Invert.lean) | Five symbols determine all separated fork parameters without an anchor for the centre. |
| `thm:five` | `five_symbols_identify` | [Rational](../lean/ThreeStateBlocks/Rational.lean) | Identification under rational bounds and a supplied centre or side of the contrast. |
| `thm:five` | `fiveOrdered` | [Known](../lean/ThreeStateBlocks/Known.lean) | A separated real fork excludes singular transitions and equal satellite means in an ordered competitor. |
| `thm:sharp` | `fiveSharp` | [Sharp](../lean/ThreeStateBlocks/Sharp.lean) | Strictly ordered real means and positive modes allow an exact four-symbol ambiguity. |
| `thm:known` | `centerIdentity` | [Known](../lean/ThreeStateBlocks/Known.lean) | A pivot at the known centre isolates the satellite persistence. |
| `thm:known` | `knownCenter` | [Known](../lean/ThreeStateBlocks/Known.lean) | A known centre distinct from both satellite means permits recovery at length four, including singular transitions. |
| `cor:fixed` | `knownSharp` | [Known](../lean/ThreeStateBlocks/Known.lean) | Three observations can agree at fixed centre, fixed entry and fixed high mean. |
| `cor:branch` | `branchFive` | [Source](../lean/ThreeStateBlocks/Source.lean) | Identification from a nonsingular source excludes every competing source, including singular ones. |
| `cor:branch` | `branchFour` | [Source](../lean/ThreeStateBlocks/Source.lean) | At a fixed branch length distinct from the import times, four symbols determine the source. |
| `thm:calibrated` | `calibratedFive` | [Origin](../lean/ThreeStateBlocks/Origin.lean) | A known ordered calibration and the tagged five-symbol law identify the fork and origin fraction. |
| `thm:calibrated` | `sourceOrigins` | [Calibration](../lean/ThreeStateBlocks/Calibration.lean) | Known calibration identifies the source and entry fraction from a fixed-length tagged law. |
