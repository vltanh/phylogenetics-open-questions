# Every rank weight above one destroys the cluster property

**Partial answer to `collienne2021.2`.** For a ranked-tree family on $k+3$ taxa sharing a cherry, the exact preserving distance is $k(1+\rho)$ and the unrestricted distance is $\min\{k(1+\rho),2k+2\}$ for every $\rho\ge0$. Every preserving path is strictly suboptimal exactly when $k(\rho-1)>2$. Thus every fixed rank weight above one violates even the existence of a preserving shortest path.

The family rules out the cluster property for every rank weight above one. The classification between zero and one and the general shortest-path complexity remain open.

The [paper](docs/paper.pdf) and [source](docs/paper.tex) give the proofs.

## Distance

A rank swap changes the least rank joining taxa 0 and 1 by at most one. An NNI cannot lower that rank while reducing the number of clades avoiding both taxa. Destroying the cherry increases their sum by one. A walk that does so therefore needs at least `2k+2` moves. At the threshold both explicit paths minimize the cost.

## Proof and formal representation

Trees are represented by their distinct ranked clades. The validity predicate
requires nontrivial clades on exactly the stated taxon set, a full root, and
ancestry compatible with rank. With `n-1` clades on `n` taxa this is the standard
binary hierarchy representation. An NNI changes exactly one clade, and contraction
of the corresponding consecutive-rank edge gives the same hierarchy; a rank move
swaps disjoint consecutive clades. These are literal ranked-tree moves.

The two universal lower bounds use simple potentials. Count the internal clades
that exclude taxon `0`; only an NNI can reduce that count, by at most one. On a
preserving path, track the rank of the unique cherry `C`; only a rank move can
change it, by at most one. The constructive paths are proved valid for arbitrary
`k`, rather than supplied as hypotheses. See the [formal correspondence](docs/formal-scope.md).

## Prior work and selection

[Collienne and Gavryushkin (2021)](https://doi.org/10.1007/s00285-021-01567-5)
posed the weighted cluster question and already proved that FindPath need not be
optimal away from weight one. That algorithm-specific failure is credited prior
work. [Collienne et al. (2021)](https://doi.org/10.1007/s00285-021-01685-0),
Theorem 2, already proved the strong cluster property at weight one.

See the [source audit](docs/research-audit.md).

## Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. Lean verifies the ranked clade constructions, both walks, the universal count bounds, both attained minima and the strict threshold. The graph interpretation uses the binary hierarchy correspondence.

The [independent checks](checks/results.json) reconstruct merger histories, verify moves by local rotations and swaps, and use exact Dijkstra distances on complete small graphs.

```sh
python3 checks/verify.py --output checks/results.json
python3 checks/source_audit.py
```

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/WeightedCluster/comparator.json
```

## Layout

- `docs/`: paper PDF/TeX, literature and repository audit, formal correspondence.
- `checks/`: independent exact checks, saved output, and static source audit.
- `lean/WeightedCluster/`: definitions, family validity, explicit moves, lower bounds, main results.
- `lean/palomar/WeightedCluster/`: Challenge, Solution, Comparator, metadata, submission instructions.
- `lean/scripts/`: copied-definition checker, target ledger, axiom audit.

## Credits and license

Apache-2.0, matching the
[repository license](../../../LICENSE).
