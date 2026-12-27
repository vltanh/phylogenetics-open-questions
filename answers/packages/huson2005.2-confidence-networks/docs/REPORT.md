# Sampling assumptions and verification scope

The question [huson2005.2](https://doi.org/10.1093/molbev/msj030) concerns exact level and balance. The containment event checks all represented splits, including weights equal to zero. A positive weight on a split outside the represented family prevents containment. The exact probabilities include the rank or site randomization.

## Independent sites

The law of each trial is a finite probability vector. The score is bounded between zero and one and nondecreasing in each candidate weight, with expectation one half at the true weight. The trial blocks and randomization are mutually independent across splits. Assigning trials before observing their values is essential for the product proof. A split with no trials receives a randomized full or empty interval. Poor allocation can make the network uninformative even at the exact level.

The [distance result](../lean/ConfidenceNetworks/Distance.lean) applies to paired products with specified nonnegative similarity expectations. For raw mismatch scores, the distance to invert is the expectation of the mismatch matrix. For agreement products it is minus the scaled log of agreement probability. The target is a nonnegative circular coefficient in that order. Interpreting either coefficient as a branch length requires the corresponding scientific model. A baseline-corrected similarity can have negative site values. The paired construction requires the asserted bounds on individual observations.

## Gaussian replicates

The characteristic-function hypothesis specifies the full measurement law. Estimating an arbitrary covariance from the rows is unnecessary. Independent replicates have common mean, known relative precisions and unknown covariance with positive diagonal. Gaussian rows may be correlated across coordinates. Singular covariance is allowed. The first grouped numerator is the latent estimation error. Its denominator and all other groups are functions of the observations alone. All original rows contribute to the center even when a final incomplete group is unused for calibration.

The fixed-scale balance criterion assumes positive probability of an internal positive finite threshold. Projection onto any selected subset retains an unconditional lower bound. For nonmeasurable selections the Lean inequality is an outer-probability statement. The independent pilot theorem gives the joint probability with a selection event, hence conditional coverage when that event has positive probability.

## Boundaries

The exact conclusions do not justify an adaptive NeighborNet order obtained on the inference sample or validate Beran's B method for discontinuous selection. The [proof map](FORMALIZATION.md) records the formal scope. The interpretations of evolutionary models, complexity estimates, illustrations and Python programs lie outside the Lean proofs. The formal site and Gaussian calculations use real numbers.
