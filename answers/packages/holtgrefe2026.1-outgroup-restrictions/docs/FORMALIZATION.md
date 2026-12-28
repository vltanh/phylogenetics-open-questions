# Proof map and verification scope

The [paper](paper.pdf) proves the reduction and arity bounds for every level $k\ge2$, with matching lower bounds at levels two and three. The [Lean library](../lean/OutgroupRestriction/) proves the reduction for families satisfying explicit structural hypotheses. It includes finite computations for the obstruction and the sharpness examples. Theorems about arbitrary phylogenetic graphs enter through the manuscript and its cited results.

The [Challenge](../lean/palomar/OutgroupRestriction/Challenge.lean) declares the comparison statements in `OutgroupRestriction`. The [Solution](../lean/palomar/OutgroupRestriction/Solution.lean) proves them from `OutgroupRestrictionProof`. The [metadata](../lean/palomar/OutgroupRestriction/formalization.yaml) and [Comparator configuration](../lean/palomar/OutgroupRestriction/comparator.json) follow [the target list](../lean/scripts/targets.json).

| Paper | Module | Proof declarations |
| --- | --- | --- |
| Theorem 1 | [Main](../lean/OutgroupRestriction/Main.lean) | `rooted_orientation_unique` |
| Theorem 1 | [Graph](../lean/OutgroupRestriction/Graph.lean) | `force_orientation` |
| Theorem 1 | [Main](../lean/OutgroupRestriction/Main.lean) | `marked_inverse` |
| Lemma 2 | [Marked](../lean/OutgroupRestriction/Marked.lean) | `nested_agreement`, `ordinary_to_deletions` |
| Proposition 3 | [Main](../lean/OutgroupRestriction/Main.lean) | `rooted_witness_counts`, `witness_two_attachment_collapse` |
| Proposition 3 | [Examples](../lean/OutgroupRestriction/Examples.lean) | `restriction_witness` |
| Theorem 4 | [Graph](../lean/OutgroupRestriction/Graph.lean) | `level_one_leaves` |
| Theorem 4 | [Examples](../lean/OutgroupRestriction/Examples.lean) | `no_source_examples` |
| Theorem 5 | [Main](../lean/OutgroupRestriction/Main.lean) | `padded_witness_bound`, `eligible_iff_padded_checks` |
| Theorem 5 | [Graph](../lean/OutgroupRestriction/Graph.lean) | `local_from_branches` |
| Theorem 5 | [Bridge](../lean/OutgroupRestriction/Bridge.lean) | `common_sources` |
| Lemma 6 | [Marked](../lean/OutgroupRestriction/Marked.lean) | `common_cuts` |
| Lemma 7 | [Graph](../lean/OutgroupRestriction/Graph.lean) | `loss_budget`, `diamond_unique` |
| Lemma 8 | [Lift](../lean/OutgroupRestriction/Lift.lean) | `two_protected` |
| Lemma 9 | [Trace](../lean/OutgroupRestriction/Trace.lean) | `decode_traces`, `trace_rigidity`, `one_probe_ambiguous` |
| Theorem 10 | [Trace](../lean/OutgroupRestriction/Trace.lean) | `trim_trace` |
| Theorem 10 | [Lift](../lean/OutgroupRestriction/Lift.lean) | `lift_cards` |
| Theorem 11 | [Marked](../lean/OutgroupRestriction/Marked.lean) | `marked_transfer` |
| Theorem 11 | [Bridge](../lean/OutgroupRestriction/Bridge.lean) | `marked_queries`, `marked_family` |
| Lemma 12 | [Graph](../lean/OutgroupRestriction/Graph.lean) | `source_budget` |
| Lemma 13 | [Profile](../lean/OutgroupRestriction/Profile.lean) | `pair_sample` |
| Lemma 13 | [Arms](../lean/OutgroupRestriction/Arms.lean) | `directed_order`, `exchangeable_arms` |
| Theorem 14 | [Profile](../lean/OutgroupRestriction/Profile.lean) | `terminal_profile` |
| Theorem 15 | [Bridge](../lean/OutgroupRestriction/Bridge.lean) | `semi_transfer`, `exclude_higher` |
| Proposition 16 | [Examples](../lean/OutgroupRestriction/Examples.lean) | `reversal_binary`, `reversal_distinct`, `marked_distinct`, `reversal_cards`, `unmarked_card` |
| Lemma 17 | [Words](../lean/OutgroupRestriction/Words.lean) | `words_unique` |
| Lemma 18 | [Words](../lean/OutgroupRestriction/Words.lean) | `charge_bound` |
| Theorem 19 | [Words](../lean/OutgroupRestriction/Words.lean) | `deck_unique` |
| Theorem 20 | [General](../lean/OutgroupRestriction/General.lean) | `arbitrary_marked` |
| Theorem 20 | [Levels](../lean/OutgroupRestriction/Levels.lean) | `anchored_transfer` |
| Lemma 21 | [Frame](../lean/OutgroupRestriction/Frame.lean) | `frame_pad` |
| Lemma 22 | [Pin](../lean/OutgroupRestriction/Pin.lean) | `pin_orbits` |
| Lemma 23 | [Pin](../lean/OutgroupRestriction/Pin.lean) | `parent_bound` |
| Lemma 23 | [Pin](../lean/OutgroupRestriction/Pin.lean) | `align_sides` |
| Lemma 23 | [Frame](../lean/OutgroupRestriction/Frame.lean) | `frame_recovery` |
| Theorem 24 | [Levels](../lean/OutgroupRestriction/Levels.lean) | `general_transfer` |
| Theorem 25 | [Frame](../lean/OutgroupRestriction/Frame.lean) | `rooted_arity` |
| Theorem 25 | [Levels](../lean/OutgroupRestriction/Levels.lean) | `all_levels` |
| Theorem 25 | [Levels](../lean/OutgroupRestriction/Levels.lean) | `all_reduced` |

## Interpretation of the conditional theorems

Labels have type `L`. Values in `M` and `V` represent leaf-labelled isomorphism classes of mixed and reduced rooted networks, respectively. The maps `F` and `G` give the restrictions of the two networks under comparison. Their values on sets with fewer than two labels are immaterial. Equality is equality of classes. The reduction needs no names for internal vertices.

[CardDefs](../lean/OutgroupRestriction/CardDefs.lean) specifies the data used in Theorems 10 and 11.

* A `Card` stores the reduced view of an ordinary deletion and the cluster below its lost block. The empty set denotes no loss. Lemma 7 shows that these data specify the ordinary card on a simple input in the given range. A nonempty cluster identifies one edge of a rooted tree. The suppressed block has a unique internal arc pattern, checked by `diamond_unique`.
* `BlockBudget` expresses degree balance, the number of vertices needed by the two successors of the internal source, and the loss of at least one reticulation before a redundant block can arise. The Lean proof derives the remaining budget and uses it to recover every card with a positive visible count.
* In `CardLaws`, `probe D y` reads the cluster after an ordinary deletion of $y$ inside the ordinary card $D$. The law supplies equality of these readings in either deletion order, by Lemma 2. For a tree view, deleting $y$ trims the lost cluster and removes a block if it ceases to separate retained labels, by the path argument in Theorem 10. Lean converts this trimming law to an ordered-pair relation, decodes the cluster by a row or column and proves joint recovery. `ProtectedBy` expresses the positive counts guaranteed outside the crucial set in Lemma 8.
* `CutTest` is the cut-arc criterion of [van Iersel and Moulton](https://doi.org/10.1007/s00285-013-0683-5) applied to reduced trinets. Suppressing a redundant blob preserves the set of proper cut clusters. A split in the rooted argument requires a proper lower part of at least two labels.

[BridgeDefs](../lean/OutgroupRestriction/BridgeDefs.lean) separates `RootedInputs`, `OrdinaryNesting` and `OrdinaryArity`. The first supplies the cut test, the graft at a common cut, and the simple-piece facts. The second reads a smaller ordinary restriction inside any ordinary card retaining its labels. The third is ordinary rooted encoding on simple pieces, which follows from the cited rooted theorems of [van Iersel and Moulton](https://arxiv.org/abs/1210.0362) and [Nipius](https://repository.tudelft.nl/file/File_7d7a36c2-10ed-4d74-a194-7e8d547c39e3). The marked proof performs strong induction on label sets, using joint recovery only when there is no nontrivial cut.

[ProfileDefs](../lean/OutgroupRestriction/ProfileDefs.lean) describes the graph inputs to Theorems 14 and 15.

* `EligibilityLaws` gives hereditary eligibility and branch representatives with a protecting set for each ineligible leaf. Their existence is the graph argument in Theorem 5. The proof checks the padding and the clipped arity, including small label sets. The paper justifies the marked projection by the LSA path calculation and the rooting characterization. Lean proves the orientation and inverse implications.
* `TerminalLaws` gives the source degree sum, the terminal-label test and preservation of paths when these labels are retained. Lemma 12 establishes the possible frames. The type `B` records the frame with terminal labels. The type `I` indexes the rigid directed paths. In the last row of the table in Lemma 12, the two exchangeable paths occupy the separate arm lists. Otherwise both lists are empty. Lean bounds the terminal set by the degree budget and recovers each list from pair restrictions. Even if each observation uses a different exchange, one common exchange suffices.
* `semi_transfer` takes nested mixed restrictions, split detection by quarnets, splicing across a bridge, the source and rooted inputs, ordinary encoding and the terminal-profile laws. It derives smaller queries from the clipped arity, then combines the marked, unmarked and split cases by induction. `exclude_higher` uses the small level witness of [Holtgrefe et al., Proposition 3.11](https://arxiv.org/abs/2610.07855v1) together with monotonicity of level. The graph proofs restrict these applications to $k=2,3$. The conditional Lean implications apply whenever the specified laws hold.

## The arbitrary-level reduction

[WordDefs](../lean/OutgroupRestriction/WordDefs.lean) models the cut-arcs of a view by a laminar family of proper nonempty clusters. A two-leaf branch has a list of literal blocks and slots for the original cuts separating the ordered pair. Each slot appears exactly once. The graph proof of Lemma 17 gives the slot positions. Lean chooses an outside label from a minimal strict supercluster, proves all other slots strictly lower and cancels the two known words. This recovers ordered words of unbounded length and distinguishes consecutive blocks.

The retention argument in Lemma 18 gives an injection from deletions losing rank to original reticulations. In the presence of a hidden block it supplies two reticulations that cannot both be charged. These are the graph inputs to `Charges`. The proof in [Words](../lean/OutgroupRestriction/Words.lean) derives the strict bound, identifies the maximum observed rank and uses a deletion avoiding any prescribed pair. The readout shared across ordinary deletions in `DeckLaws` represents ordinary nesting. [General](../lean/OutgroupRestriction/General.lean) performs the rooted induction. In [Levels](../lean/OutgroupRestriction/Levels.lean), `anchored_transfer` takes only queries retaining the chosen mark.

[PinDefs](../lean/OutgroupRestriction/PinDefs.lean) describes the action on unmarked reticulations indexed in reverse topological order. `BinaryParents` supplies one choice bit given the earlier images. `Transports` specifies the effect of composing permutations on a condition prescribing the image of a side orbit. [Pin](../lean/OutgroupRestriction/Pin.lean) codes permutations by all but their final image, proves the halving bound by injection and assembles independent exchanges. The classification of the kernel by disjoint pairs of isomorphic coloured subtrees is the graph argument in Lemma 23. The `region` of a leaf records that pair or the absence of one. `wrong` compares the copy of the label in a lift of a permutation with its required copy.

[FrameDefs](../lean/OutgroupRestriction/FrameDefs.lean) gives the readout conditions for a marked generator. Here `order x y` means that, when the labels share a side, their relative positions agree. The law gives the orbit conditions, copy comparisons and order comparisons seen in a query retaining the crucial labels. It supplies the trinet comparisons at the rooted boundary $c=r=k$ and identifies the network from aligned side words. [Frame](../lean/OutgroupRestriction/Frame.lean) proves the query budget and combines these inputs. The low-rank trinet result is the cited input in `SimpleInput`.

Theorem 24 corresponds to `general_transfer`, which takes ordinary rooted encoding on simple pieces. In Theorem 25, `rooted_arity` derives that premise from the generator and trinet inputs. Then `all_reduced` proves the reduced rooted bound and `all_levels` the mixed bound. Lean uses the arity parameter $k+1$. When the manuscript uses $q\ge k+1$, instantiate the bound in the structural laws with $q-1$ on the same class of inputs and supply the ordinary assertion at $q$. The unrestricted competitor step is `exclude_higher` with the separate level-witness assumption. The graph proofs of the hypotheses and the cited input theorems lie outside the Lean library.

The [manuscript dependencies](paper_routes.tsv) and [differences in scope](route_differences.tsv) identify where graph arguments enter as hypotheses or where a finite certificate covers a particular assertion.

## Finite graphs and executable checks

[Defs](../lean/OutgroupRestriction/Defs.lean) and [ExampleDefs](../lean/OutgroupRestriction/ExampleDefs.lean) use finite sets of directed integer pairs. In Proposition 3 the labels $a,b,c,z$ are $1,8,9,7$. The hidden vertices are $2,4,5,6$. The pruning and suppression operations produce the two trinet arc sets directly. For Theorem 4 the degree and topological order certificates check the examples with every leaf directly below a reticulation. In Proposition 16 the root is 0, the top label is 2, bottom labels are 10 through 12 and the mark is 13. An adjacency obstruction separates the full graphs. The deletion schedules prune dead ends and suppress unary vertices, and explicit permutations identify the corresponding rooted card arc sets. The case omitting the mark compares the arcs and undirected edges after suppressing the root. The path and blob interpretation of these operations is in the paper.

The Python checks use separate graph implementations of ordinary LSA and mixed up-down restriction. [verify.py](../checks/verify.py) exercises the outgroup identity and local eligibility. [decks.py](../checks/decks.py) tests every proper cluster and pair of probes through nine labels, the diamond fixtures, the rooted and mixed lower bounds, path placements without eligible leaves and sampled simple networks. [generators.py](../checks/generators.py) enumerates rooted simple generators with positive rank $r\le3$ and places $\max(4,r+2)$ leaves, including the terminal leaves. It compares each lifted card with the directly computed ordinary restriction. [placements.py](../checks/placements.py) tests the permutation codes on acyclic origin digraphs through rank five, local choices of independent exchanges and the exceptional trinet comparison on mirrored binary trees through rank six. It uses a downstream third leaf when testing order. [words.py](../checks/words.py) reads the binet templates from the reduced graph and cancels known prefixes and suffixes. It tests repeated and permuted nonisomorphic blocks, nested chains, the extremal charge bounds and recovery from indexed views with independently renamed vertices.

Run from the package root using Python 3.10 or later and PyYAML for metadata.

```sh
python3 -B checks/verify.py
python3 -B checks/decks.py
python3 -B checks/generators.py
python3 -B checks/placements.py
python3 -B checks/words.py
cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 -B scripts/sync_targets.py --check
python3 -B scripts/update_metadata.py --check
```

[Audit.lean](../lean/scripts/Audit.lean) imports every library module and the Solution with `import all`. It checks each declaration with `Lean.collectAxioms`, permitting only `propext`, `Classical.choice` and `Quot.sound`, and writes the dependencies to `.lake/route_deps.tsv`. The independent Challenge contains intentional proof admissions.

With Comparator and the export tools available, run from the Lean project root.

```sh
python3 -B ../checks/comparator.py .
```
