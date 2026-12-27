# Direct hardwired Robinson–Foulds distance by forest leaf groups

**Partial answer to `asano2012.1`.** Let $M,E$ count vertices and arcs across the inputs. Cut all arcs entering vertices with multiple parents. Let $g$ count components containing labelled sinks across both forests, including an extra group on each side with missing labels. On an address-sized word RAM with $w=\Theta(\log(M+E+2))$ and word-sized labels, exact multiset RF takes deterministic $O((M+E)(1+g/w))$ time and $O(M+E)$ words without building the cluster collections. A reduction from Orthogonal Vectors gives a conditional obstruction to a truly subquadratic general algorithm.

Every vertex contributes its reachable labelled sinks with multiplicity, including the sinks themselves. The algorithm allows arbitrary reticulation indegrees and unequal label sets. It runs in linear time for $g=O(w)$, including bounded total reticulation, and improves the general packed time bound when $g=o(n)$ for $n$ distinct labels. When $g$ is proportional to $n$ a strict speedup remains open.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Algorithm](solve.py) · [Tests](check.py) · [Lean statements](lean/palomar/DirectRF/Solution.lean)

## How to compare the networks

A vertex reaches either all or none of each foreign tree’s labelled sinks. In its own tree it selects an interval in depth-first order. Compare the membership bits of representatives of the leaf groups in both networks. The groups split by a cluster can be found by scanning a sparse set of labels and testing its local subtree. Only the intersection of the split groups can hide a disagreement. There an interval in the first order is determined among arbitrary subsets by its size, rank sum and squared rank sum.

If $h$ counts the reticulations in both inputs then $g\le h+4$. The [spanning-tree approach](../asano2012.2-deterministic-runs/direct.md) gives another direct method at bounded total reticulation. The [bounded-level result](../asano2012.2-deterministic-runs/README.md) uses the spread of the native orders.

## Running the comparison

Supply a JSON array of networks in topological order with root index zero. Each adjacency list gives child indices. Use `null` for internal vertices and distinct integer or string labels for sinks. The example has an extra occurrence of the full cluster on the right, so the result is `1/2`.

```sh
echo '[{"children":[[1,2],[],[]],"labels":[null,"a","b"]},{"children":[[1,2],[2,3],[],[]],"labels":[null,null,"a","b"]}]' | python3 -B solve.py
python3 -B check.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The Python reference uses dictionaries and comparison sorting. The deterministic time bound uses radix and counting sorts as specified in the paper. The tests compare the certificate under deletions, split groups, cross-network key equality and mixed multiplicities with explicit oracles. They include narrow batches, repeated clusters, missing labels and graphs encoding Boolean vectors.

## Verification

Lean proves the reachability lemmas, deletion property under scan-order conditions, split detection criterion, interval moment test, cross-network key equivalence, multiplicity and distance identities and Boolean criterion for orthogonality. The paper constructs the forests, orders and packed operations, proves the running time and gives the graph reduction. The Python program is a reference implementation.

The [Challenge](lean/palomar/DirectRF/Challenge.lean) contains independent statement placeholders for the [comparator](lean/palomar/DirectRF/comparator.json). The audit covers the library and Solution.

| Declaration in `DirectRFChallenge` | Manuscript |
|---|---|
| `entry` | Lemma 2, reaching a different tree through its root |
| `inside` | Lemma 2, paths within a tree |
| `propagate` | Lemma 3, color of an unremoved residual neighbor |
| `certificate` | Lemma 3, preservation after vertex deletion |
| `marks` | Lemma 4, completeness of the tests outside a possible marked group |
| `marked` | Lemma 4, soundness of a mismatch |
| `unique` | Lemma 5, uniqueness of a split identifier |
| `away` | Lemma 5, agreement outside a split group |
| `expand` | Lemma 5, separating polynomial in terms of moments |
| `interval` | Lemma 5, unique minimizing subset |
| `compare` | Lemma 5, equivalence of keys and rows |
| `discard` | Lemma 4, rejection for distinct split groups |
| `refine` | Section 5, joint class refinement |
| `multiplicity` | Section 4, multiplicity of a shared key |
| `distance` | Section 1, multiset symmetric difference |
| `orthogonal` | Proposition 6, Boolean criterion from coordinate paths |
