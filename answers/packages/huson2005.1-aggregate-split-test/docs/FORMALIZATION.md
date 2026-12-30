# Proof map

[Paper](paper.pdf) · [TeX](paper.tex) · [Declaration table](theorem-map.tsv) · [Proof references](paper_routes.tsv) · [Verification](VERIFICATION.md)

The [statement table](theorem-map.tsv) identifies the declarations by paper label, proof module, library name and Comparator name. The [definition interface](../lean/AggregateSplits/Statements.lean) imports only definitions. [Challenge](../lean/palomar/AggregateSplits/Challenge.lean) and [Solution](../lean/palomar/AggregateSplits/Solution.lean) expose matching statements under `AggregateSplitsTarget`. The mathematical library is in `AggregateSplits`.

## Independent site vectors

* [SiteDefs](../lean/AggregateSplits/SiteDefs.lean) and [Site](../lean/AggregateSplits/Site.lean) state the independent sampling assumptions and prove the exponential error bound, the adaptive capacity inequality and the simultaneous contrast bound.
* [FourPoint](../lean/AggregateSplits/FourPoint.lean) proves the cut obstruction directly using incompatible bipartitions. [Witness](../lean/AggregateSplits/Witness.lean) transfers the error bound to weighted directed quartet gaps, with type I and type II bounds. The test of compatible distances uses the cut obstruction for its null.
* [ProjectionDefs](../lean/AggregateSplits/ProjectionDefs.lean) and [Projection](../lean/AggregateSplits/Projection.lean) specify the circular cut columns, compute their inverse by cyclic jumps, and prove simultaneous control under every representing order.

## Circular supports and computation

* [Core](../lean/AggregateSplits/Core.lean) defines completion families, scores, thresholds, candidate confidence sets and interval triangulations. [CircleDefs](../lean/AggregateSplits/CircleDefs.lean), [Circle](../lean/AggregateSplits/Circle.lean), [Polygon](../lean/AggregateSplits/Polygon.lean) and [Completion](../lean/AggregateSplits/Completion.lean) relate incompatible cuts to crossing diagonals, prove the dimensions and family size bound, and extend noncrossing supports to maximal ones.
* [Polygon](../lean/AggregateSplits/Polygon.lean) proves the interval certificate for every maximizing table. [Optimal](../lean/AggregateSplits/Optimal.lean) proves existence and identifies the residual from the optimum.

## Probability laws and calibration

* [Envelope](../lean/AggregateSplits/Envelope.lean) takes a supremum over all compatible means. [Normal](../lean/AggregateSplits/Normal.lean) specializes to independent standard normals. [Simulation](../lean/AggregateSplits/Simulation.lean) gives a rank bound under pointwise domination for independent simulations, including ties.
* [Mixture](../lean/AggregateSplits/Mixture.lean) and [Quantile](../lean/AggregateSplits/Quantile.lean) give the law of the sum of positive squares and positive critical values. [Widths](../lean/AggregateSplits/Widths.lean) supplies the interval and pair thresholds.
* [Confidence](../lean/AggregateSplits/Confidence.lean) proves joint coverage and equality for a full support. [Completion](../lean/AggregateSplits/Completion.lean) characterizes nonemptiness of the confidence set.

## Power

* [Moments](../lean/AggregateSplits/Moments.lean), [Residual](../lean/AggregateSplits/Residual.lean) and [Deviation](../lean/AggregateSplits/Deviation.lean) yield moment formulas and one-sided deviation and quantile bounds. [Power](../lean/AggregateSplits/Power.lean) bounds power for an arbitrary family and specializes to polygon parameters, allowing a capped signal.
* [Shift](../lean/AggregateSplits/Shift.lean) and [Information](../lean/AggregateSplits/Information.lean) implement the Gaussian density tilt and control expectations of all measurable tests with values in the unit interval. [Consistency](../lean/AggregateSplits/Consistency.lean) proves the detection scale.
* [Pair](../lean/AggregateSplits/Pair.lean) calibrates the pair rule. [PairTail](../lean/AggregateSplits/PairTail.lean) and [PairPower](../lean/AggregateSplits/PairPower.lean) bound the shifted tail and power. [Crossings](../lean/AggregateSplits/Crossings.lean) sharpens the bound by injecting oriented crossings into sets of endpoints.

The [scope report](REPORT.md) distinguishes these proofs from implementation details, cost accounting and numerical examples.
