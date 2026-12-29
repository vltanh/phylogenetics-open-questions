# Lean proof map

[Numbered manuscript statements](theorem-map.tsv) · [Challenge](../lean/palomar/AllLevelsAPX/Challenge.lean) · [Solution](../lean/palomar/AllLevelsAPX/Solution.lean) · [Kernel checks](VERIFICATION.md)

## Domain and encoding

[`Defs`](../lean/AllLevelsAPX/Defs.lean) uses finite natural-number vertex sets, arc lists and a taxon-to-leaf function. The vertex numbers need not be consecutive. A graph satisfying `Valid N n k` has a bijection between the initial interval of $n$ taxa and its tips. The predicate `block` tests connectivity before and after deleting any one vertex. The level condition bounds all such sets, equivalently the maximal ones. The exit count in `reduced` applies to maximal blocks. A triplet is a sorted ingroup pair and an outgroup. The score uses the existence of a switching separately for each request.

The source digraph has a nonempty list of distinct loopless arcs, with opposite arcs allowed. `support` unions the observed taxa and `renumbered` sorts them into consecutive slots. The objective `targetOpt` uses the renumbered set. [`Renumber`](../lean/AllLevelsAPX/Renumber.lean) proves that the full dense support is attained and transports frequencies. The [coordinate lemmas](../lean/AllLevelsAPX/Coordinates.lean) transport the selected triplets and scores. The ranks used to break ties are injective on source vertices even when some are isolated.

The label of a source vertex $v$ is $3v$. A private frame marker at slot $s$ in group $g$ has label $3\operatorname{pair}(g,s)+2$. The anchor names are $6i+1$ and $6i+4$. Slot indices are zero based.

| Level | Slots | Sink $x$ | Comparison arm $z$ | Opposite arm $h$ |
| --- | --- | --- | --- | --- |
| $1$ | $4$ | $3$ | $2$ | $0$ |
| $k \ge 2$ | $5k-2$ | $5k-3$ | $4k-5$ | $4k-3$ |

## Realizations and competing networks

* [`Frame`](../lean/AllLevelsAPX/Frame.lean) proves `frame_shape` and `pattern_active` for every positive level. The [ladder](../lean/AllLevelsAPX/Ladder.lean) and [blob proof](../lean/AllLevelsAPX/LadderBlob.lean) implement the inductive path additions. The [expansion](../lean/AllLevelsAPX/Expansion.lean) inserts copies of a leaf or a new first attachment on the comparison arm. Switching clusters with multiple frame taxa lift to unions of the assigned fibres. Theorems `direct_model` and `canonical` prove existence of valid one-blob networks of the specified score for each source order.
* [`Prune`](../lean/AllLevelsAPX/Prune.lean) and [`Projection`](../lean/AllLevelsAPX/Projection.lean) restrict a competitor to the ancestors of an injected frame. `prune_frame` preserves each positive switching display. [`FrameRigidity k`](../lean/AllLevelsAPX/GeometryDefs.lean) concerns a pruned network on precisely the marker taxa. It requires a marked [`Subdivision`](../lean/AllLevelsAPX/TraceDefs.lean) with the two specified terminal paths. This hypothesis includes the single-frame uniqueness theorem and the paper's cleaning step. It says nothing about other leaves, the comparison, a common order or the objective.
* [`Lifting`](../lean/AllLevelsAPX/Lifting.lean) proves the internal rank argument. In a maximal containing block, enlarging the subdivision strictly increases arcs minus vertices. The level bound rules this out and leaves no unused internal arc. [`Outlets`](../lean/AllLevelsAPX/Outlets.lean) and [`Terminals`](../lean/AllLevelsAPX/Terminals.lean) recover the closed pendant regions and the arms of a fork. `lift_frame_of_rigidity` gives the joint placement with a permutation of the entire internal arc list.
* [`Forks`](../lean/AllLevelsAPX/Forks.lean) compares two forks sharing their sink marker and opposite label. A displayed comparison implies `Precedes`. [`Order`](../lean/AllLevelsAPX/Order.lean) proves transitivity, irreflexivity and the numeric extension by predecessor counts. The definition reads the whole network, so comparisons made in nested blobs give one order.
* [`Projection`](../lean/AllLevelsAPX/Projection.lean) gives `recover_order` and `direct_bound`. They use `FrameRigidity k`. The rank returned by `recovered` controls the actual score and additive loss. An optimum exists among networks with one blob. In [`Simple`](../lean/AllLevelsAPX/Simple.lean) the exit condition applies to that blob. Requiring its exits to lead to individual tips imposes the score ceiling $B_k m+k$.
* [`Frequency`](../lean/AllLevelsAPX/Frequency.lean) and [`Renumber`](../lean/AllLevelsAPX/Renumber.lean) bound all taxon appearances on the direct instance. [`Subcubic`](../lean/AllLevelsAPX/Subcubic.lean) and [`Cover`](../lean/AllLevelsAPX/Cover.lean) handle the degree-three source and its cover maps. An undirected edge gives both ordered pairs in `Instance.A`. The [reduction](../lean/AllLevelsAPX/Reduction.lean) gives the source identity, the scale and loss bounds and the strict ratio implication. The instance maps and frequency bounds hold independently of rigidity.

## Anchored variants

The argument `false` of `observations` gives the shared anchors and `true` gives the shear links. `direct` is separate. The theorems `local_count`, `bounded_occurrence` and `canonical` take just the domain hypotheses. `repair_of_rigidity`, `affine_optimum_of_rigidity` and `l_constants_of_rigidity` require `FrameRigidity k`. The optimum proof supplies both the order bound and the realizing network to `affine_optimum_given_transfers`.

[`Links`](../lean/AllLevelsAPX/Links.lean) bounds the length and incidence of the shear list. [`Boundary`](../lean/AllLevelsAPX/Boundary.lean) proves the partition estimate given `CutEstimate`. No optimum or hardness transfer requires this estimate.

The [paper](paper.pdf) supplies the derivation of frame rigidity, the optional geometric alignment argument, the spectral inequality, polynomial-time analysis, approximation algorithm and complexity classification. The numerical table uses [switching enumeration](../checks/check.py). The [source report](REPORT.md) lists the external inputs.
