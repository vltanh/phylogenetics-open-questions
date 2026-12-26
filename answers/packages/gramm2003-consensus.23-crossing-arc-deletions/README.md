# Arc-preserving common subsequences with few deletions in two crossing matchings

[Theorems 2 and 7](docs/paper.pdf) answer [gramm2003-consensus.23](../../../questions/gramm2003-consensus.23.json). Two-sided arc-preserving common subsequence is fixed-parameter tractable in K = k_A + k_B for arbitrary crossings in two matchings. With a nested second input the decision takes O(4^{k_A} 3^{k_B} (n+1)) time. The general algorithm uses a bounded-degree graph with partial permutations outside neighborhoods of deletions.

The input words are linearly ordered and the annotations are matchings. Deleting a position removes its incident arc. Both the presence and absence of arcs must agree on the remaining positions. A position can have at most one mate. This is the crossing class of [Gramm, Chapter 8](https://d-nb.info/973911271/34#page=167).

The graph assigns a nearby partner or gap to each position. Away from gaps a partner determines the shift of nearby matches and the image of an arc mate. The reduction permits \(K(6K+1)\) exceptional positions in each word. [Section 5](docs/paper.tex) gives the graph algorithm and its time analysis.

## Running the searches

Use zero-based ranks, with arcs listed in lexicographic order and the smaller endpoint first. In `checks/solver.py`, `mixed` takes a nested second input. `near_nested` allows arbitrary matchings and branches on a minimum cover of crossings. In `checks/bands.py`, `solve` returns a list of matched pairs or `None`.

```sh
python3 -B checks/check.py --exhaustive
cd checks
python3 -B - <<'PYTHON'
from solver import Word
from bands import solve
a = Word(tuple("abcde"), ((0, 3), (1, 4)))
b = Word(tuple("abde"), ((0, 2), (1, 3)))
print(solve(a, b, 1, 0))
PYTHON
```

The graph code solves the local constraints by backtracking and reconstructs the canonical marking. The complexity theorem uses recursive separation and path propagation. The nested reference routine uses a subset of the shortcuts in the published algorithm.

## Formal scope

Lean proves the crossing obstruction, mixed search and marker reduction with a correct nested oracle, the leaf charge and choice bounds, and the unconditional equivalence with the bounded graph instance. The graph proof includes propagation, boundary substitution, representative bounds, isolation, majority, assembly and recursion size. Flow and coloring constructions, algorithm organization, asymptotic time, the interval cover algorithm and software correspondence are paper arguments.

[Proof map and sources](docs/REPORT.md) · [Solution](lean/palomar/CrossingDeletion/Solution.lean) · [Comparator configuration](lean/palomar/CrossingDeletion/comparator.json)

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

The [candidate matching method](candidate-matches/README.md) uses a viability condition and can also apply to annotations with shared endpoints.
