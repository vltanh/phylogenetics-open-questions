# Lean scope

The [definitions](../lean/ConstrainedBME/Defs.lean) use finite labeled leaf sets, an undirected tree and complementary sides for each split. The [proofs](../lean/ConstrainedBME/Main.lean) cover:

- Backbone constraint preservation given a single central split replacement.
- The BNNI score delta in terms of the branch averages.
- The positive-score logarithmic iteration bound and the probability bound from a seed event and an empirical score event.
- The allowed-port MaxCut score and the penalty inequality that excludes the third port state.
- The unordered mass of a symmetric zero-diagonal, row-normalized coefficient system and the resulting affine score transform.
- The sum identity for replacing one element of a finite relabeling orbit with a bijection onto ordered pairs.

The manuscript proves the graph-to-split exchange rule, Cartesian graph factorization, row normalization for actual tree path weights, complexity of the constrained implementation, and the graph and population facts used by the seeded consistency statement. It also proves that the explicit branch gadgets realize the MaxCut objective, constructs the signed tree-matrix decomposition and affine permutations, and assembles the polynomial-time threshold reduction and NP certificate. The Lean interfaces take the appropriate split replacement, row sums, local gadget scores, seed and score events, or orbit bijection as hypotheses.

From the package directory run `python3 checks/verify.py` and `python3 checks/independent.py`. In `lean/`, run `lake build`, `lake env lean scripts/Audit.lean`, and `lake comparator --config=palomar/ConstrainedBME/comparator.json` in a Comparator environment. The challenge contains statement stubs. The solution uses only `propext`, `Quot.sound`, and `Classical.choice`.
