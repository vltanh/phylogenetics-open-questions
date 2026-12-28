# Path counts and strict descendants in phylogenetic network comparison

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

Paired leaf orders and moments of degrees zero through two separate path-count vectors exactly. On rooted networks with h vertices of indegree at least two in total, this computes multiset μ-distance in O(h+1) scalar sweeps. For unweighted tripartitions, packing ordinary and dominator descendants into words gives an exact comparison in O((M+E)(1+d/w)) time and linear space for M vertices, E arcs, d shared leaves and word width w.

Exact comparison uses the same distinct leaf labels in both networks. Tripartition scores require nonempty edge sets and allow matching against edge heads or all vertices. Random integer and small-prime sweeps also handle repeated and internal marks. Their outputs are lower bounds with finite failure guarantees under independent uniform sampling.

## Example

Run the following commands from the package root with Python 3.10 or newer.

```sh
python3 -B distances.py example.json
python3 -B algorithm.py example.json --method modular
python3 -B algorithm.py example.json --method integer
```

The [example](example.json) compares a network containing a hybrid vertex to a tree. The exact μ-distance is 4 and the normalized tripartition score is 15/56 under either matching rule. In a cherry with a stem, the stem head has the same tripartition as the root of the cherry without a stem. Matching only edge heads gives 1/6 and allowing the root gives zero.

The input contains `first` and `second` graphs. Each graph lists `nodes` with distinct string identifiers in `id`. Use `children` for outgoing neighbours and `mark` for the leaf taxon. The exact program reports μ-distance alone if either graph has no arcs. The random program accepts `--mode marked` for more general DAGs. Its probability bound assumes independent uniform draws. A fixed seed serves only for reproducible examples.

Lean verifies literal paths, scalar sweeps, finite collision bounds, prime supply, exact moment comparison from forest certificates, dominator parents, mask semantics, normalized charges and joint rank refinement. The paper gives the depth-first certificate construction, the data structures and cost analysis. Python uses binary lifting and dictionary interning. The word RAM bound uses linear dominator construction and radix sorting.
