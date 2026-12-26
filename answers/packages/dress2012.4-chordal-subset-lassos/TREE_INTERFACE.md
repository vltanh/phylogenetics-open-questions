# Exact formal boundary

The Lean theorem is genuinely conditional on a graph-independent representation of a binary tree. No cover, triangle, shelling, or reconstruction conclusion is assumed.

## Branch system

`BinaryBranchSystem X I` consists of a branch label `branch : I → X → Fin 3` and two properties:

1. For distinct interiors `u,v`, there are branch indices `i,j` such that every leaf `a` has `branch u a = i` or `branch v a = j`.
2. For every finite retained set `S` with at least three leaves, and each `x ∈ S`, an active interior has only `x` in its `x` branch among `S`. An interior is active exactly when its three branch labels all occur on `S`.

Every ordinary finite binary phylogenetic tree satisfies these properties. Choose the directions toward one another for (1), and the parent of `x` in the restricted tree for (2). Paper Lemma 1 proves this interpretation. The interpretation is not itself a Lean graph theorem.

## What the source proofs derive

- Strong compatibility forces the replacement neighbor for every surviving interior.
- Deleting a simplicial observed leaf preserves coverage.
- Finite induction produces a triangle across the three branches at every active interior.
- Parent branch labels give the actual two possible displayed quartet orientations for each missing cord.
- Recursion extracts an observed finite cord set of size `2|S|−3`, with no reversed duplicates, and finite five-cord derivations of every missing pair.
- Two four-point inequalities force the missing value in each derivation. Agreement on selected pairs therefore implies agreement on all retained pairs.

The shelling object is an inductive finite derivation; it is not a stored list of pairs. Unfolding finite derivations and retaining first occurrences gives a list. The Python implementation returns and independently checks that list.

## External background

- A finite graph is chordal exactly when every nonempty induced subgraph has a simplicial vertex. `ChordalOn` uses this characterization directly.
- Proper binary-tree distances are symmetric four-point distances and satisfy strict quartet inequalities for displayed quartets.
- Full leaf distances determine the proper weighted tree.
- A binary tree has `2n−3` edges, so fewer linear distance observations cannot lasso all weights.

These are published or elementary background, not custom Lean axioms. They are stated and cited in the paper. The Python MCS implementation and graph mutation code are not formally refined from Lean. The uniform nonchordal quartet graph construction has a hand proof; only its general signed-attachment cancellation identity is a Lean target.

## Verification status

The draft was reviewed at source level by separate agents. Definitions, statement synchronization, placeholder scans, exact finite certificates, and metadata checks are distinct from Lean elaboration. The draft has **not been compiled or kernel-verified**. No assertion of successful `#print axioms`, Comparator, or NanoDa execution is made.
