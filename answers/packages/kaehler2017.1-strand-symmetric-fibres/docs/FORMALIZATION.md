# Formalization map

The [statement table](theorem-map.tsv) connects the [paper](paper.pdf) to the [Challenge](../lean/palomar/StrandFibres/Challenge.lean) and [Solution](../lean/palomar/StrandFibres/Solution.lean).

## Models and quantifiers

* [Defs](../lean/StrandFibres/Defs.lean) defines strictly positive interior fits, the hidden Markov sum, row independence and perturbations. An open interval of alternatives excludes equivalence under any hidden-state permutation.
* [ViewDefs](../lean/StrandFibres/ViewDefs.lean) allows regular channels with zero entries. A separating family distinguishes hidden rows by cross products. [ScoreDefs](../lean/StrandFibres/ScoreDefs.lean) specifies the observable linear system.
* [TreeDefs](../lean/StrandFibres/TreeDefs.lean) represents a rooted topology by its smallest pair clades. A branching root is required. Every proper path ending at a branching clade must mix some input rows. No asymmetry is assumed below the root. The data equations in `Generates` use all distinct pairs and triples with one outgroup across the root. The proof first identifies the root-spanning relation from pairs.
* [LabelDefs](../lean/StrandFibres/LabelDefs.lean) permits chains of ordered conditional links between comparable clades. Upward links use Bayes' rule. `Identical` compares clades, root weights and every path between nested clades.
* [ExampleDefs](../lean/StrandFibres/ExampleDefs.lean) specifies the cherry and edge matrix. `trioData` uses the required pair and outgroup slots. Values in unused triple slots play no role in `Generates`.

The [source discussion](SOURCE_AUDIT.md) distinguishes the two-taxon result from reconstruction on branching trees. Graph marginalization and the [exact tests](../checks/verify.py) lie outside Lean.

## Correspondence

| Paper label | Target | Proof module | Content |
|---|---|---|---|
| `thm:identity` | `observation_invariant` | [Algebra](../lean/StrandFibres/Algebra.lean) | Inverse mixing preserves every joint probability. |
| `thm:interior` | `perturb_interior` | [Interior](../lean/StrandFibres/Interior.lean) | The small interval preserves the interior model and the joint table. |
| `thm:distinct` | `perturb_not_relabelled` | [Algebra](../lean/StrandFibres/Algebra.lean) | Distinct parameters cannot agree after a hidden row permutation. |
| `thm:limit` | `perturb_tendsto` | [Interior](../lean/StrandFibres/Interior.lean) | Each perturbed coordinate converges to its original value. |
| `thm:channels` | `extended_observation_invariant` | [Algebra](../lean/StrandFibres/Algebra.lean) | Fixed descendant channels preserve indistinguishability. |
| `lem:collision` | `collision_iff_not_asymmetric` | [FourState](../lean/StrandFibres/FourState.lean) | A positive DNA vector fails asymmetry precisely at a collision. |
| `lem:collision` | `collision_involution` | [FourState](../lean/StrandFibres/FourState.lean) | Each collision supplies a nontrivial involution commuting with complementation. |
| `lem:collision` | `dna_simple` | [Threshold](../lean/StrandFibres/Threshold.lean) | Asymmetry of a positive DNA vector is equivalent to simple complement ratios. |
| `thm:exception` | `exceptional_family` | [FourState](../lean/StrandFibres/FourState.lean) | Every exceptional interior fit has arbitrarily close inequivalent alternatives. |
| `lem:columns` | `flow_separated` | [Basis](../lean/StrandFibres/Basis.lean) | Columns of an invertible channel separate hidden indices after positive rescaling. |
| `thm:views` | `identify_views` | [Views](../lean/StrandFibres/Views.lean) | Separating weights identify the view matrices up to a common permutation. |
| `cor:pair` | `identify_pair` | [Views](../lean/StrandFibres/Views.lean) | The complemented joint table yields the second view under strand symmetry. |
| `thm:criterion` | `interior_criterion` | [Threshold](../lean/StrandFibres/Threshold.lean) | The DNA root criterion is necessary and sufficient for identifiability in the interior. |
| `lem:products` | `neutral` | [Operations](../lean/StrandFibres/Operations.lean) | The identity is a symmetric regular channel. |
| `lem:products` | `channel_product` | [Operations](../lean/StrandFibres/Operations.lean) | Symmetric regular channels compose. |
| `lem:products` | `mixing_serial` | [Contraction](../lean/StrandFibres/Contraction.lean) | A shared output persists under further regular transitions. |
| `lem:decrease` | `intensity_difference` | [Contraction](../lean/StrandFibres/Contraction.lean) | Loss of intensity is a weighted sum of squares. |
| `lem:decrease` | `intensity_strict` | [Contraction](../lean/StrandFibres/Contraction.lean) | A mixing transition decreases intensity strictly at simple ratios. |
| `thm:observable` | `solve_contrast` | [Score](../lean/StrandFibres/Score.lean) | A linear system on the joint table gives the intensity of the ancestral marginal. |
| `thm:observable` | `score_maximum` | [Score](../lean/StrandFibres/Score.lean) | The observable score is maximal precisely for pairs separated at the root. |
| `thm:root` | `root_resolution` | [Root](../lean/StrandFibres/Root.lean) | Pair marginals identify the root split relation and the root channels to leaves. |
| `thm:branches` | `resolve_branches` | [Root](../lean/StrandFibres/Root.lean) | Outgroup triples recover root channels to branching clades up to permutations. |
| `lem:clade` | `pair_clade` | [Canopy](../lean/StrandFibres/Canopy.lean) | A pair clade contains a third leaf exactly when one of the enlarged pairs has that clade. |
| `thm:topology` | `recover_topology` | [Recover](../lean/StrandFibres/Recover.lean) | The pair and triple marginals identify every smallest clade. |
| `thm:paths` | `recover_channels` | [Recover](../lean/StrandFibres/Recover.lean) | Comparable path matrices agree up to consistent node permutations. |
| `thm:paths` | `labels_commute` | [Label](../lean/StrandFibres/Label.lean) | Every compatible permutation commutes with strand complementation. |
| `lem:order` | `dlc_order` | [Label](../lean/StrandFibres/Label.lean) | Strict diagonal maxima in each column determine the row order. |
| `lem:order` | `identify_order` | [Label](../lean/StrandFibres/Label.lean) | An anchoring chain fixes each state order, including along reversed links. |
| `thm:rooted` | `rooted_identification` | [Label](../lean/StrandFibres/Label.lean) | A common marginal table identifies the ordered rooted process. |
| `ex:strict` | `edge_witness` | [Example](../lean/StrandFibres/Example.lean) | A positive symmetric channel with diagonal column maxima reaches a collision. |
| `ex:strict` | `strict_example` | [Trio](../lean/StrandFibres/Trio.lean) | A rooted cherry violates internal asymmetry and satisfies ordered identification. |
