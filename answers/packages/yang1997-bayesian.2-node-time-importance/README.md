# Importance sampling for a ranked phylogeny’s ordered node times

**Question** [yang1997-bayesian.2](../../../questions/yang1997-bayesian.2.json)

The [manuscript](docs/paper.pdf) gives an importance sampler for the fixed-history marginal likelihood in Eq. (13) of Yang and Rannala (1997). The conditional age CDF and ratios of successive order statistics turn the ordered prior into independent beta variables. The sampler mixes this prior with a product-beta guide and weights each draw by the whole mixture density. It preserves the order of all ages and can draw the birth–death parameters from their original hyperprior.

The estimator is unbiased with finite variance when the prior second moment is finite. The note proves a relative-variance comparison and gives a strict gain for a class of fully observed binary clock alignments and nearby substitution rates. The strict bound depends on the guide and compares variance at equal numbers of likelihood evaluations. The pilot and density evaluations also consume computation. [Yang and Rannala, pp. 719–720 and 723](https://doi.org/10.1093/oxfordjournals.molbev.a025811)

Run the reference implementation and finite checks from the package directory.

~~~sh
python checks/importance.py
python checks/importance.py --sites 8 --substitution 0.255
python checks/verify.py
~~~

The example uses a Yule quantile and a full three-tip likelihood with discordant sister-tip states. The verifier enumerates internal states for three- and four-tip data, checks 1,364 moment cases in exact rational arithmetic and compares the numerical estimator against quadrature at matched and perturbed rates. It also tests a fitted guide in a hierarchical example. The general estimator accepts the likelihood function and conditional prior quantile as arguments.

The [draft Lean statements](lean/NodeTimeImportance/Main.lean) cover the coordinate law, mixture estimates and variance, the perturbation criterion, the shifted beta densities and the explicit binary examples. The source uses real-valued densities for both conditional and joint estimators and states the single-cherry rate bound used in the perturbation. Nine proof bodies remain unfinished. The [standalone Palomar archive](submission.zip) includes the manuscript, checks and pinned Lean source. Lean and Comparator compilation were deferred.
