# Inference from incomplete quarnets and the limits of bounded rules

[Paper](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Sources](RESEARCH.md) · [Verification](SUBMISSION.md)

The result for `huber2018.3` is **Claimed**, AI reviewed and Lean verified. It concerns the undirected binary level-1 networks of [Huber, Moulton, Semple and Wu](https://doi.org/10.1007/s11538-018-0450-2).

## Which missing observations are forced?

Assign one quarnet to each missing four-taxon support. Joining consistency and inference tests on windows of up to five taxa decides whether the data have a completion. If so, the semantic closure is exactly the intersection of the completions. The cost of the join procedure in the paper is polynomial for bounded numbers of shared unknowns. The procedure allows cycles and cuts with arbitrary triangle flags.

```sh
python3 -B checks/inference.py checks/missing.json
```

Supply distinct labels in `taxa` and observations in `quarnets`. A `cycle` gives the circular order. A `cut` gives the paired sides and `triangles` gives their Boolean flags. The output reports compatibility. A compatible instance includes one dense completion and all forced rows, including observations. The Python solver joins windows sequentially and can require exponential space.

## Anchored cycle data

If each observation is a four-cycle containing a common anchor, a single cycle preserves every displayed input row. Maximum-weight compatibility is equivalent to Maximum Betweenness. The decision problem is NP-complete even on thin inputs. For every fixed premise bound there are thin, incompatible inputs on which no sound rule with that bound can infer a new quarnet or a contradiction. The [Fano example](checks/fano.json) is closed under the published rules and has optimum five out of seven.

```sh
python3 -B checks/solve.py checks/fano.json
```

Specify the `anchor` and a list of `constraints` with circular `order` and optional nonnegative rational `weight`. Set `require_thin` to false to permit conflicting rows. The exact subset solver returns a maximizing cycle graph and retained indices. Ties in weight favor more observations, so zero-weight input still contributes to compatibility.

## Proof scope

Lean checks the dense-table solver and its closure identities, the recursive cactus argument, the subset recurrence and the family of local obstructions. The paper applies the published dense characterization and gives the graph interpretation, complexity analysis and Betweenness reduction. The Python programs are checked independently against graph restrictions and executable Lean procedures.

[Challenge](lean/palomar/AnchoredCycle/Challenge.lean) · [Solution](lean/palomar/AnchoredCycle/Solution.lean) · [Comparator](lean/palomar/AnchoredCycle/comparator.json) · [Metadata](lean/palomar/AnchoredCycle/formalization.yaml) · [Archive](palomar-source.zip) · [License](LICENSE)
