# Biconvex recognition and minimum vertex cover from lists, matrices and intervals

[Manuscript](docs/paper.pdf) · [Source](docs/paper.tex) · [Lean statements](lean/palomar/BiconvexInput/Challenge.lean) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

[Gusfield, Eddhu and Langley (2004, Section 3.1)](https://doi.org/10.1142/S0219720004000521) ask whether the graph operations used to screen sites for a gall and delete conflicting sites admit a linear time bound. Ordinary adjacency lists give linear time in the input size for biconvex recognition and minimum cover. Dense lists force quadratic cost in the vertex count for both tasks, even with all degrees given. The recognition bound allows sorted lists. The cover bound uses unordered lists of connected biconvex graphs. One given column order with row endpoints supports both tasks in vertex-linear time.

| Representation | Recognition | Minimum cover on a biconvex graph |
| --- | --- | --- |
| Ordinary adjacency lists | $O(v+e)$ | $O(v+e)$ |
| Dense unordered lists | $\Theta(v^2)$ | $\Theta(v^2)$ |
| Individual adjacency entries | $\Theta(v^2)$ | $\Theta(v^2)$ |
| Ordered columns and row intervals | $O(v)$ | $O(v)$ |

Here $v$ counts vertices and $e$ counts edges. Each list probe reads a neighbor by position on either side. The cover lower bound for lists assumes arbitrary list order without adjacency tests. Entry lower bounds use individual cells without degrees or the exact edge count. Randomized trees use finite seeds and per-input error. Endpoint algorithms take the interval representation as input.

The cover construction exchanges incident edges while preserving all degrees and the biconvex promise. The optimum falls by one. A common permutation hides the exchanged neighbor in the affected lists. In a separate sparse construction, a single changed sequence entry creates a conflict edge. These binary sequences satisfy the rooted conflict definition. They need not come from a galled tree.

## Compute an order and a minimum cover

```sh
python3 -B code/intervals.py code/biconvex.json
python3 -B code/intervals.py code/example.json
```

The [solver](code/intervals.py) uses Python 3.10 or later and the standard library. Give the number of `columns` and an array of `rows`. A nonempty row is an inclusive interval of zero-based column indices. Use `null` for an isolated row.

A positive answer includes a row order in which every column neighborhood is consecutive. A negative answer identifies a rising triple in the set defined by the endpoint criterion. Both outputs contain a minimum vertex cover and a matching of equal size. The matching and cover require only the convexity of each row in the supplied order.

## Verification

Lean proves the endpoint criterion on components, the greedy schedule and optimal cover, adaptive lower bounds, sparse conflict matrices, the sorted list simulation, the biconvex staircase cover gap, the common list prefixes and the permutation argument.

The [proof map](docs/FORMALIZATION.md) describes the boundary between the mathematical results, the executable solver and the word RAM cost analysis. See the [credits](docs/CREDITS.md) for the classical input-size algorithms.
