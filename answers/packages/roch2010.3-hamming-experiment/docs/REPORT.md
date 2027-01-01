# Mathematical and formal audit

The [correspondence](../CLAIM_MAP.md) follows the [paper](paper.pdf) and identifies the public comparison targets. The [paper routes](paper_routes.tsv) list the dependencies of the numbered arguments, including the unnumbered main theorem. The [scope differences](route_differences.tsv) concern prescribed confidence.

## Main theorem

The Gram identity gives equality of column spaces. The Lean proof uses inclusion and rank equality, the finite-dimensional version of the kernel proof. It extends letter indicators by goodness, extends equality of match counts in each argument and uses changes in one input letter to recover the site and state permutations. The kernel averages uniformly on a realizing orbit. Orbit sums give the exact likelihood factor for single-orbit fibres. The risk inequality holds for every real test with values in the unit interval, which includes the expectation of a randomized loss at any fixed parameter.

The dimension induction in Lean bounds survival on the selected observations, including the fixed history. The induction in the article can discard tests already passed. On a branch those tests are fixed and remove the same inadmissible candidates. No finite cardinality of the family of real coefficient arrays is assumed. Conditioning uses finite masses and applies at every positive history.

Each edge has an independent refresh bit. A function depending only on complementary bits has the same average conditional on no refresh in the selected segment when the conditioning event is possible. The proof uses the unnormalized identity even when this event has probability zero. The selected tip's color on a marked segment is uniform by a permutation at its origin. Reindexing all colors proves symmetry, and multiplying site probabilities proves spread. The comparison bound and its exponential decay are formal results. Taking infima over decision procedures, the exact-arithmetic enumeration and the bit complexity argument are on paper.

## Extensions

For Theorem A the paths may come from any family satisfying the stated incidence and ordering properties. Selecting one leaf per distinct incoming edge gives a sample size bounded below by the leaf count divided by the maximum multiplicity. The proof combines this estimate with the same simulation kernel. The passage from an undirected binary tree to these lists and the example with copied leaves are paper arguments. The [finite checks](../checks/finite.py) compare marked paths with conditional transition products and verify strict Bayes loss for specified star parameters.

For Theorem B the finite decision game has an arbitrary parameter type and finite observation and action types. A finite obstruction to a success guarantee follows from compactness. Sion's minimax theorem in Mathlib gives a prior on the finite subfamily. The coordinatewise maximum under the product prior gives the required upper bound on joint success. Its attainment by coordinatewise decisions is explained on paper. The anchor swap identity and the logarithmic change of size are verified. Sampling a whole scaffold independently of the inputs requires dependence among its retained vertices. The proof on paper gives the simulation of the product decision problem, its topology restriction and the infimum argument. Lean states this simulation premise explicitly. The use of the main theorem to transfer asymptotic success to counts is a paper application of the checked finite risk comparison.

## Verification

The comparison targets use the same signatures as the public theorems. The definition check matches the independent statement block against the library. The [audit](../lean/scripts/Audit.lean) traverses local declarations including private lemmas and the solution. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. Proof placeholders occur in the independent Challenge only. Stock Comparator, independent kernel replay and module replay are described in the [reproduction instructions](../README.md#reproduction).

## Place in the literature and open questions

Roch's comparison concerns constants for inference methods. This paper separates the observations from the algorithms and treats complete exact counts. The [literature audit](../SOURCE_AUDIT.md) distinguishes binary span recovery, empirical joint tables and multicuts. For longer alignments it remains to relate the probability of competing partitions to the actual risk of a statistical decision. Recovering the partitions without exponential enumeration beyond logarithmic length presents a separate algorithmic question.
