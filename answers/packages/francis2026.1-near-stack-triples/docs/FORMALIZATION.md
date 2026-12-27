# Rooted triple reconstruction in Lean

The [draft](paper.pdf) and [formal statements](../lean/palomar/NearStack/Challenge.lean) use binary normal networks with fixed leaf labels. The theorem `NearStackChallenge.embedded_reconstruction` states Conjecture 1.4 with display by a subdivision. The equivalent switching statement is `NearStackChallenge.conjecture_one_four`. Both require a common leaf set and the absence of near-siblings. Neither restricts near-stacks or the size of the leaf set.

## Correspondence

[Network definitions](../lean/NearStack/Defs.lean) use integer vertex identifiers, a root and a finite set of arcs. Every nonroot vertex has positive indegree, so acyclicity gives a path from the root. A nonreticulation head has a unique incoming arc and cannot be the head of a shortcut. A [subdivision](../lean/NearStack/EmbeddingDefs.lean) specifies divergent branches at each fork inside a subgraph of indegree at most one. Unique parents prevent divergent paths from meeting again. Only the specified paths are needed.

The [test](../lean/NearStack/RecDefs.lean) uses `Pair` on possibly repeated arguments. On distinct leaves it agrees with `HasTriple`. A repeated close pair is true exactly when the outgroup is different. [Transport](../lean/NearStack/RecTest.lean) checks that the conditions depend only on the given labels and triples. [Reduction](../lean/NearStack/RestrictionDefs.lean) specifies the surviving vertices, arcs, labels and triples.

| Paper | Proof module | Theorems in `NearStackProof` |
| --- | --- | --- |
| Lemma 1 | [Embedding](../lean/NearStack/Embedding.lean) | `embedding_iff` |
| Proposition 1 | [Weak](../lean/NearStack/Weak.lean) | `weak_disjoint`, `weak_candidate_unique` |
| Lemma 2 | [Cherry](../lean/NearStack/Cherry.lean) | `cherry_iff` |
| Lemma 2 | [Restriction](../lean/NearStack/Restriction.lean) | `ordinary_reduction`, `retic_reduction` |
| Proposition 2 | [Eligible](../lean/NearStack/Eligible.lean) | `eligible_head_order`, `eligible_head_unique` |
| Proposition 2 | [Restriction](../lean/NearStack/Restriction.lean) | `unique_attachment` |
| Theorem 1 | [Reduce](../lean/NearStack/Reduce.lean) | `minimal_collision_has_no_shared_cherry` |
| Lemma 3 | [RecRigidity](../lean/NearStack/RecRigidity.lean) | `quartet_rigidity` |
| Theorem 2 | [Restriction](../lean/NearStack/Restriction.lean) | `representative_test`, `candidate_visibility` |
| Theorem 2 | [RecRecognize](../lean/NearStack/RecRecognize.lean) | `recognition` |
| Theorem 3 | [RecReconstruct](../lean/NearStack/RecReconstruct.lean) | `reconstruction`, `no_small_collision` |
| Theorem 3 | [Equivalence](../lean/NearStack/Equivalence.lean) | `iso_triples`, `conjecture_one_four` |
| Theorem 3 | [Embedding](../lean/NearStack/Embedding.lean) | `embedded_reconstruction` |
| Lemma 4 | [Table](../lean/NearStack/Table.lean) | `table_terminal`, `table_paired`, `table_outgroup` |
| Proposition 3 | [Witness](../lean/NearStack/Witness.lean) | `witness_five_false_positive`, `witness_seven_misses_cherries`, `witness_seven_rules` |

The [root module](../lean/NearStack/Main.lean) exports the results in `NearStack`. The [Solution](../lean/palomar/NearStack/Solution.lean) supplies their proofs to the independent comparison targets. [Theorem labels](../lean/scripts/targets.json) align the declarations with the [paper dependencies](paper_routes.tsv).

The proof of recognition uses [sufficiency at a reticulation](../lean/NearStack/RecJunction.lean), the [visibility argument](../lean/NearStack/RecCover.lean) and [exclusion of a tree parent](../lean/NearStack/RecNoSibling.lean). For the reconstruction theorem, [restriction of switchings](../lean/NearStack/Restrict.lean) and [lifting isomorphisms](../lean/NearStack/Restore.lean) implement the minimality argument. The ten-leaf implication follows by specialization of the unbounded theorem. The running time, data structures and Python census are manuscript and executable results.

## Local replay

From the package root, use the [pinned toolchain](../lean/lean-toolchain) and dependency revisions in the [Lake manifest](../lean/lake-manifest.json).

```sh
python3 -B checks/sync_palomar.py --check
cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 -B ../checks/comparator.py .
```

The [audit](../lean/scripts/Audit.lean) imports the entire proof library and Solution, checks every declaration with `Lean.collectAxioms` and emits `.lake/route_deps.tsv`. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The intentional admissions are isolated in Challenge. The [Comparator replay](../checks/comparator.py) uses fresh exports and checks the Solution with Lean, NanoDa and verified con-ron.
