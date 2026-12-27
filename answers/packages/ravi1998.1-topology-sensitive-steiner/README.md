# Topology-dependent guarantees for leaf-subset Steiner labeling

For every finite tree and every fixed choice of exact subset medians, a recursive edge weighting bounds the candidate optimum relative to any reference labeling. Its maximum is strictly below two, even when branching exceeds the subset budget. The bound can improve on the finite-leaf factor. For fixed budget and variable metric scoring tables, the companion star examples give a matching worst-case supremum of two.

For [ravi1998.1](../../../questions/ravi1998.1.json), the algorithm chooses an exact median for each nonempty subset of at most `p` input leaf occurrences. The candidate set includes the leaves. Dynamic programming minimizes the total edge length with each internal label drawn from this set. Tied median choices are fixed before the analysis. Distinct occurrences can carry the same sequence.

## Computing the factor

Start the root at `(a,b) = (0,0)`. For a node with `d` children, use `u = min(a,d−2)` if `d ≤ p` and `u = d−2` otherwise. Give each outgoing edge weight `q = 1 + (u+b)/d` and pass `(1,q)` to the children. The maximum of one and all edge weights bounds the approximation ratio. The proof can either use the selected median or pass the nearest child representative as both label and representative. The optimizer never needs the reference labeling.

For `p = 3`, take a ternary root above three fans of `d > 3` leaves each. The factor `2−1/d` improves on `2−2/(3d)`. The [companion construction](../ravi1998.2-small-subset-median-barrier/docs/paper.pdf) gives star instances approaching two for every fixed budget `p ≥ 2` when the alphabet and metric scoring table can grow.

For the median-only argument with branching at most `p`, the root weight is one. If nonroot branching lies in `[d,p]`, the factor is at most `(d+1)/(d−1)` and the depth-`h` envelope is `(d+1−2/d^h)/(d−1)`. This extends the [regular-tree analysis](https://doi.org/10.1016/S0166-218X(98)00079-1).

The [certificate program](checks/certify.py) checks every edge and internal vertex as root after suppression of degree-two vertices. It takes the minimum of the resulting topology factor and the [finite-leaf bound](https://doi.org/10.1007/BF01955679). For internal degrees 5, 6, 5 on a path and budget five, the [example](checks/example.json) gives [8/5](checks/example-certificate.json) versus the leaf bound 11/6.

## Files

| File | Purpose |
|---|---|
| [docs/paper.pdf](docs/paper.pdf), [source](docs/paper.tex) | Self-contained research manuscript with the exact scope and proof |
| [lean/SteinerTopology/](lean/SteinerTopology/) | Finite tree, literal candidate set, constructed finite law, proofs |
| [lean/palomar/SteinerTopology/](lean/palomar/SteinerTopology/) | Independent Challenge, Solution, Comparator configuration, metadata |
| [checks/certify.py](checks/certify.py) | Exact rational topology-certificate CLI |
| [checks/example.json](checks/example.json), [certificate](checks/example-certificate.json) | Tree example with certificate `8/5` |
| [checks/verify.py](checks/verify.py), [results](checks/results.json) | Independent exact finite experiments and candidate dynamic programs |
| [RESEARCH.md](RESEARCH.md) | Related results and model assumptions |
| [FORMAL_SCOPE.md](FORMAL_SCOPE.md) | Statement correspondence and explicit external boundaries |
| [PALOMAR.md](PALOMAR.md) | Local verification |

## Run the certificate and source checks

Run from the package directory.

```sh
python3 checks/certify.py checks/example.json
python3 checks/verify.py
python3 lean/scripts/sync_interfaces.py --check
```

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. See [theorem correspondence](FORMAL_SCOPE.md) and [verification](VERIFICATION.md).
