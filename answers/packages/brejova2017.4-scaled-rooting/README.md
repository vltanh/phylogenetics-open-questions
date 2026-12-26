# Scaled isometric reconciliation with unknown roots

For positively weighted gene and species trees, the algorithm describes every feasible positive gene-length scale and root position. It permits nonbinary vertices, repeated gene-to-species assignments, and missing species. Its reconciliation model preserves ancestor distances and permits an ancestral species stem and simultaneous events. [Brejová et al. (2017)](https://doi.org/10.1186/s13015-017-0108-x)

For fixed roots $q,r$ and scale $\alpha>0$, reconciliation exists exactly when all gene leaves have the same signed offset $b=\alpha d_G(q,i)-d_S(r,\mu(i))$ and every mapped species-leaf distance is at most the scaled gene-leaf distance. The unique image of a gene point at depth $t$ is the point at depth $\alpha t-b$ on its mapped species leaf ray. A species stem of length $\max(b,0)$ suffices.

For an edge root with coordinate $x$ in the gene tree, set $z=\alpha x$. Root chart pairs then give linear feasibility cells in $(\alpha,z,y)$. The algorithm returns their exact scale projections, a rational point in each nonempty cell, and a full map for one feasible pair. Both roots free give an $O(N^3)$ arithmetic bound. A fixed gene root gives $O(N^2)$, including one full witness. The optional full witness per cell has an $O(N^4)$ bound with the path-walk implementation. [Paper](docs/paper.pdf) · [LaTeX source](docs/paper.tex)

The published fixed-scale algorithm computes root locations in linear time under a bounded gene-degree condition and cubic time in general. The prescribed-root case is its fixed-coordinate slice. [Brejová and Královič (2020)](https://doi.org/10.3390/a13090225)

## Run

```sh
python tools/reconcile.py examples/two_edges.json
python tools/reconcile.py examples/duplicated_missing.json --output result.json
python checks/verify.py
```

The JSON object contains `gene`, `species`, and `leaf_map`. Each tree gives `edges` as triples `[vertex, vertex, length]` and `leaves` as vertex-to-label assignments. Positive integer and rational-string lengths are accepted, including exact decimal strings. Labels are unique within each tree, and different gene labels can map to the same species. An optional `root` names an internal vertex of that tree. A prescribed point inside an edge can be supplied as a subdivision vertex. Singleton trees are already rooted. An optional top-level `scale` prescribes the positive multiplier.

Cells use coordinates `[alpha, z, y]` and an explicit strictness flag for each halfspace. Gene root coordinates recover as `z / alpha`. Pass `--all-maps` for one full witness per nonempty cell. The cell formula gives the unique map at each point represented by that cell.

## Lean

The Lean statements cover the quotient of shared prefix rays, the leaf criterion and unique map, the stem bound, the pair-distance threshold, and local chart equivalence. Run `lake build` from `lean/`. The [verification record](VERIFICATION.md) describes the extracted archive replay. [Challenge](lean/palomar/ScaledReconciliation/Challenge.lean) · [Solution](lean/palomar/ScaledReconciliation/Solution.lean) · [Comparator](lean/palomar/ScaledReconciliation/comparator.json) · [Archive checksum](submission.zip.sha256)
