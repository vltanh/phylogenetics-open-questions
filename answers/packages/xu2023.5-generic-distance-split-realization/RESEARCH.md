# Research context for `xu2023.5`

## What the conjecture requires

[Xu and Ané](https://doi.org/10.1007/s00285-022-01847-8) define a compatibility filter on the splits passing the four-point test in Definition 12. A counterexample to Conjecture 9 must rule out every equivalent network of the permitted levels. A mismatch between the generating network's tree of blobs and the distance split tree is insufficient. Their level-two Example 1 illustrates this distinction. It produces a split absent from the generating tree of blobs, but the distance-equivalent tree realizes it. The [author preprint](https://arxiv.org/abs/2110.11814) gives the switching identity in Proposition 14 and the degree-two replacement in Proposition 4.

[Rasschaert's SSRN abstract](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7292396) announces a six-taxon level-five counterexample and a pentagonal inequality on the distances to a forced internal gate. This citation concerns the abstract. The full paper and its verifier have not been examined here. The [level-three witness](lean/DistanceSplit/Witness.lean) uses an explicit network and [an inequality on observed distances](lean/DistanceSplit/Bridge.lean) derived by classifying cuts compatible with the proposed bridge.

## Why the split fails to be realizable

The taxa e and f have independent, identically distributed parental choices. This makes their distances to each outside taxon equal. The strict inequalities on crossing quartets force the split through the compatibility filter. Any realizing bridge would persist in every switched tree, confining each edge contribution to a cut compatible with that split. Testing the separating inequality on these cuts suffices because weighted tree distances are nonnegative sums of cut distances.

The witness yields a uniform lower bound for approximating the observed distances with a network containing that bridge. The proof does not require independent choices in the competing law. The bound concerns approximation subject to a prescribed bridge. Small arbitrary perturbations can destroy the equalities defining the distance split itself.

## Why generic realization holds

[Ané et al., Lemma 1](https://doi.org/10.1007/s00285-024-02050-7) characterizes binary quartets with one displayed topology. [Allman et al., Theorems 2 and 3](https://doi.org/10.1007/s00285-022-01838-9) supply a graphical inference rule and the parameter-free step reconstructing full-network stars from induced quartet labels. The color invariant preserves each proposed separator through this rule. Resolved global quartets retain their orientation in every switching, giving the common-split characterization. The catalogue package for `frohn2025.1` gives a separate approach through paths in the rooted graph.

[Rhodes et al.](https://doi.org/10.1016/j.aam.2024.102804) give the planar result in Propositions 6.1 and 6.2, a five-taxon common-split lemma in Lemma 7.4, and an example outside the outer-labelled planar class displaying only two topologies in Figure 9. The pointwise criterion here uses the number of distinct quartets displayed on each support. The generic theorem applies without this restriction. Distinct comparisons can use different inheritance corners, so specializing to fixed lengths preserves every factor, including on the zero-hybrid-length face. A radial polynomial argument gives full measure and density.

The deterministic threshold assumes a bound on the error of each distance. Statistical rates would require a sampling model.
