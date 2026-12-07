# Optimizing rooted and anchored triple display in phylogenetic networks

This package addresses `ebert2026-triples.4`. For both LCA-based display conventions, maximizing required and minimizing forbidden triples is NP-complete in its threshold form. The common-close-leaf restrictions give exact descriptions of the realizable relations. An unrestricted rooted relation on one close leaf is realizable exactly when it is acyclic. The corresponding anchored relation is realizable exactly when it is a strict partial order.

The full model chooses active LCAs through leaf clusters. It compiles to weighted MaxSAT and reconstructs a concrete network from a model. Solving for each forbidden-count cap and retaining the nondominated points gives the complete Pareto frontier.

- [Paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](SOURCE_AUDIT.md)
- [MaxSAT compiler, decoder, and common-leaf solver](checks/encode.py) and [independent checks](checks/verify.py)
- [Lean definitions](lean/TripleObjective/Defs.lean) and [Lean proofs](lean/TripleObjective/Main.lean)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Run `python checks/encode.py input.json > problem.wcnf` to produce the weighted MaxSAT instance. An input file has the following structure.

```json
{
  "leaves": ["x", "a", "b", "c"],
  "required": [["x", "a", "b"], ["x", "b", "c"]],
  "forbidden": [["x", "a", "c"]],
  "anchored": false
}
```

Use `--forbidden-cap f` to impose a hard cap and maximize required display, or `--penalty k` to set a scalar forbidden penalty. The certificate decoder `--decode model.json` takes a JSON array of positive variable IDs in a solver's model. If a cap was used, pass the same cap to the decoder. The output contains the parent-to-child edges and the two displayed sets, indexed by the input labels. The standalone package emits the optimization instance for an external weighted MaxSAT solver and uses a small independent exact SAT search in its own checks.

Run `python checks/verify.py` to check common-leaf realizations, weighted order scores, and SAT display and budget constraints against independent enumeration. Lean proves network-to-cluster display preservation, common-leaf acyclicity, anchored transitivity, the displayed-subgraph score bound, and Pareto cap recovery. The manuscript proves the converse network constructions, complexity classification, CNF implementation, and order-based algorithm.
