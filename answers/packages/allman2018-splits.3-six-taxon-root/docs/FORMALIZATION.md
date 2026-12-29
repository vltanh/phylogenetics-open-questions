# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/SixTaxonRoot/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/SixTaxonRoot/Challenge.lean) imports definitions and the [Solution](../lean/palomar/SixTaxonRoot/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `prop:gaps` | [Formulas](../lean/SixTaxonRoot/Formulas.lean) | `score_gap_left` |
| `prop:gaps` | [Formulas](../lean/SixTaxonRoot/Formulas.lean) | `score_gap_right` |
| `thm:margin` | [Main](../lean/SixTaxonRoot/Main.lean) | `root_score_margin` |
| `thm:margin` | [Main](../lean/SixTaxonRoot/Main.lean) | `central_root_tie` |
| `thm:margin` | [Main](../lean/SixTaxonRoot/Main.lean) | `margin_sharp_at_boundary` |
| `thm:margin` | [Main](../lean/SixTaxonRoot/Main.lean) | `rooted_data_margin` |
| `thm:root` | [Main](../lean/SixTaxonRoot/Main.lean) | `root_score_unique` |
| `thm:root` | [Main](../lean/SixTaxonRoot/Main.lean) | `rooted_data_unique` |
| `thm:root` | [Main](../lean/SixTaxonRoot/Main.lean) | `root_identifiable` |
| `thm:robust` | [Main](../lean/SixTaxonRoot/Main.lean) | `dataScore_lipschitz` |
| `thm:robust` | [Main](../lean/SixTaxonRoot/Main.lean) | `root_score_robust` |
| `thm:robust` | [Main](../lean/SixTaxonRoot/Main.lean) | `empirical_winner_certified` |
| `lem:pool` | [Symmetry](../lean/SixTaxonRoot/Symmetry.lean) | `pooled_probabilities` |
| `lem:pool` | [Range](../lean/SixTaxonRoot/Range.lean) | `pooled_range` |
| `lem:pool` | [Range](../lean/SixTaxonRoot/Range.lean) | `pooled_extreme` |
| `lem:pool` | [Means](../lean/SixTaxonRoot/Means.lean) | `pooled_mean` |
| `thm:sample` | [Sampling](../lean/SixTaxonRoot/Sampling.lean) | `contrast_tail` |
| `thm:sample` | [Sampling](../lean/SixTaxonRoot/Sampling.lean) | `pooled_root_error` |
| `thm:small` | [Quartet](../lean/SixTaxonRoot/Quartet.lean) | `quartet_ambiguity` |

Lean checks the finite Kingman history experiment, the linear contrasts, margins, symmetry of split probabilities, pooled sampling bounds and quartet ambiguity. The continuous-time interpretation, all-taxon reduction, level rule and software are outside Lean.

[Defs](../lean/SixTaxonRoot/Defs.lean) encodes the pair-merger experiment and [Tables](../lean/SixTaxonRoot/Tables.lean) checks the conditional fractions by kernel reduction. [Symmetry](../lean/SixTaxonRoot/Symmetry.lean) checks the representatives for each pooled mask. [Range](../lean/SixTaxonRoot/Range.lean) tests compatibility using bit intersections and proves the sharp bound. [Means](../lean/SixTaxonRoot/Means.lean) computes the expectation from the individual marginals.

The finite probability law and exponential bound in [Law](../lean/SixTaxonRoot/Law.lean) and [BoundedSample](../lean/SixTaxonRoot/BoundedSample.lean) use the concentration argument of the catalogue package `huson2005.3`. The event includes equality at the threshold. The population and sampling arguments require different inputs. The former uses the survival parameters and exact merger counts. The latter takes a finite law on compatible split sets with these individual marginals and independent draws across loci.

The generic rooting result for `allman2018-star.4` combines the published all-taxon argument with the formalized exceptional case. [Quartet](../lean/SixTaxonRoot/Quartet.lean) checks the contrasting small-tree calculation using the first merger on a pendant lineage set.
