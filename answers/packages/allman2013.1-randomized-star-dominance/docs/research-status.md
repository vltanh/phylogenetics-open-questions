# Research status and next steps

## Original question and chosen scope

Question `allman2013.1` asks whether node numbering can reduce STAR's small-sample topological bias simultaneously across species trees, or on average under a species-tree model. It originates in Section 4 of Allman, Degnan and Rhodes (2013), DOI [10.1089/cmb.2012.0101](https://doi.org/10.1089/cmb.2012.0101). The question is marked **partial**, not settled.

We prioritized exact two-locus rooted quartets because they admit a complete finite inference kernel while retaining both species-tree shapes, all positive finite branch lengths, all node numberings, and all labelings. The final result gives an implementable randomized rule and a complete optimality characterization within the class of fixed mixtures that uniformly dominate standard STAR. It strengthens isolated star-limit examples to an exact global comparison on this full continuous parameter family.

The finite-sample accuracy result is about the probability of the correct labeled rooted topology. An exact check of 675 ordered input-pair and balanced-output combinations shows that the rule preserves each balanced output probability profile by profile. Consequently it preserves shape probabilities for every two-locus input law, including the source paper’s four-way species star. The later companion PR repeats the rule and proves this stronger identity. It also gives branch-specific optimality cells and a three-locus failure example. The present package gives the complete class-mixture dominance polytope and a heterogeneous-locus failure example. [Related PR #100](https://github.com/vltanh/phylogenetics-open-questions/pull/100)

## Established

1. All real normalized numberings have exactly seven full-kernel equivalence classes, including the degenerate endpoints and the special tie at `2/3`.
2. Choosing class L with probability `1/3` and H with probability `2/3` improves whole-topology recovery strictly for every positive finite caterpillar quartet and preserves it for every balanced quartet.
3. Class H strictly improves caterpillar recovery over both M and the originally discussed `(4,3,1)` numbering in T; balanced recovery is unchanged.
4. The complete set of fixed class mixtures uniformly no worse than standard STAR is a four-vertex polytope.
5. The proposed L/H distribution uniquely maximizes recovery within that polytope, with equality at even one interior caterpillar forcing that class distribution.
6. All results include uniform per-merge UPGMA ties and arbitrary leaf relabeling. The finite MSC laws are explicit, and independent exact computations agree with the Lean results.

The related broad performance question `allman2013.5` is advanced in this restricted setting; its catalogue row was not changed in this question-specific PR.

## Prior-art audit

Read and distinguished the following primary sources, with a follow-up search for exact finite-sample dominance and generalized STAR numbering optimization:

- [Allman, Degnan and Rhodes (2013), full paper](https://jarhodesuaf.github.io/papers/STARandGeneralizations.pdf), especially Sections 4 and 6. Generalized STAR consistency, the two star-limit probabilities `19/81` and `21/81`, and the suggestion to explore randomized numbering are already present there. We claim none of those as new.
- [Degnan (2013), PSB paper](https://psb.stanford.edu/psb-online/proceedings/psb13/degnan.pdf). It analyzes distance means, variances and normal approximations, explicitly distinguishing optimization of an individual distance inequality from recovery of the whole correct tree. Our result concerns the exact latter event.
- [Degnan and Salter (2005)](https://doi.org/10.1111/j.0014-3820.2005.tb00891.x), with [accessible author-hosted PDF](https://www.asc.ohio-state.edu/kubatko.2/degnan_salter2005.pdf), for standard MSC gene-tree probability background.

The searched sources did not reveal the exact uniform-dominance classification proved here. An independent agent repeated the recent-literature search and found the same baseline. This is a bounded research audit, not proof of novelty; expert literature review is still needed.

## Limits that block immediate extension

The proof uses two iid loci. For independent but differently distributed loci on the same caterpillar topology, take branch exponentials `(1/10,9/10)` at one locus and `(9/10,1/10)` at the other. Exact evaluation gives gain `-54909913/2700000000`. Thus the same rule does not extend unchanged to every heterogeneous-locus model. The package records this counterexample as a checked computational result, not a formal theorem.

The arbitrary-sample quartet numbering-profile routine is included as an exploration tool. A complete class or dominance theorem for three or more loci has not been established. The number of comparison states and classes grows; reusing the two-locus weights without a new argument would be unjustified. No claim is made for more than four taxa, gene-tree error, dependence, or data-adaptive numbering.

The highest-value continuation is exact three-locus quartet dominance, followed by a criterion explaining when a fixed class-mixture improvement persists for a whole locus-count family. Another useful direction is identifying the maximal heterogeneous-locus parameter region where the displayed two-locus rule remains beneficial. These are recorded rather than represented as solved. The twenty original formal targets passed the pinned build and sandboxed default Lean kernel.
