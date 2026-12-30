# Optimal parsimony refinement at degree four

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Sources](docs/SOURCE_AUDIT.md) · [Formalization](docs/FORMALIZATION.md) · [Local checks](SUBMISSION.md)

**Claimed** for [dcm2.2](../../../questions/dcm2.2.json) and [wu2008.2](../../../questions/wu2008.2.json). The decision problem is NP-complete for fully observed binary characters at maximum degree four. The number of sites may grow. Every unresolved vertex lies on a single path with a pair of pendant cherries at each variable.

## Hard instances

For every mode assignment, the site score is the clause baseline plus one if the site has no matching literal. Completing neutral modes as negative never raises the score. This yields a decision equivalence at every excess budget, including satisfiability at zero excess.

A signed cut construction has `4n+2` distinct taxon sequences and `2n` distinct balanced sites. Every site differs from the common mixed-cherry background at exactly four positions. At each cherry tip the taxon sequence has only two exceptions to a constant state. A cut of size at least `k` exists precisely at refinement budget `2n(2n−2) + floor((2n−k)/2)` for the signed graph.

```sh
python3 -B checks/cuts.py checks/cubic.json
```

The [encoder](checks/cuts.py) takes a simple cubic graph with vertices numbered from zero and an inclusive cut threshold. It connects two copies by a matching and alternates signs on Euler circuits. For the [complete graph on four vertices](checks/cubic.json), threshold four becomes twelve in the signed graph and gives a parsimony budget of 226.

## Optimizers

A variable is active at a site when both cherries are homogeneous. With at most one active variable per site, collecting the three costs for each variable and minimizing independently is exact. Every site at distance at most three from the mixed background satisfies this promise. The radius threshold applies to this tree family and this background.

```sh
python3 -B checks/radius_solver.py checks/example-radius.json --witnesses
python3 -B checks/resolve.py checks/profile.json --fixed 1 --witnesses
python3 -B checks/resolve.py checks/profile.json --q 2
```

Each character string lists the left endpoint, the blocks `A0 A1 B0 B1` in variable order and the right endpoint. The background is `0` followed by `0101` per variable and a final `1`. Characters have unit weight. The [unary solver](checks/radius_solver.py) rejects sites outside its promise. Its example has optimum six. The working buckets use linear space in the variables in addition to the parsed input.

The [general solver](checks/resolve.py) accepts a list of zero-based variables covering every co-active pair. It tries every assignment on those variables and optimizes the rest independently. On the [sample profile](checks/profile.json) fixing variable 1 suffices and the optimum is 20. Alternatively, `--q` takes a positive integer and guarantees total score at most `1+1/q` times optimum. It selects neutral modes on sufficiently long paths and uses exact search otherwise.

## Verification

**AI reviewed and Lean verified.** The [proof map](docs/FORMALIZATION.md) links the budget, site and algorithmic results to their Lean proofs. Complexity classifications and implementation bounds are derived in the manuscript. The [Independent Set construction](variants/dcm2.2-binary-degree-four-refinement/README.md) gives a separate reduction.
