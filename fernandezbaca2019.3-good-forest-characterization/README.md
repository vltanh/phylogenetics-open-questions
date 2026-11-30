# Good spanning forests in phylogenetic compatibility

**Partial — question `fernandezbaca2019.3`.** Exact static optimization is characterized; full-execution maintenance cost and the empirical explanation remain open.

## Results and attribution

- For an independent marked set `S`, permitted internal marked sets `B` are exactly those for which `G[(V−S)∪B]` is connected. This gives exact cardinality and nonnegative-weight objectives.
- If marked vertices have degree at most two, quotient the components of `G−S` and solve a weighted minimum spanning tree. The maximum number of marked leaves is `|S|−components(G−S)+1`. The solver returns an actual witnessing tree.
- Common-anchor Set Cover incidence graphs are initial display graphs of **compatible rooted-star profiles**. Static optimization is NP-hard even when each input star has at most four children. This bounds the input-tree outdegree, not the maximum degree of the display graph.
- Compatible binary two-taxon profiles can force every marked root internal, ruling out every positive universal good fraction.

The generic leaf/connectivity characterization is **prior work**: Rahman–Kaykobad (2005), restated by Li–Toulouse (2006), Theorem 1.3. The common-anchor Set Cover reduction is **the same known reduction** as Li–Toulouse Theorem 2.1. This package supplies their explicit phylogenetic application, the binary snapshot reduction and implementation, and matching graph proof drafts. No novelty is claimed for those general graph results. The later optimal linear-time IDPP algorithm of Bernardini–Bonizzoni–Gawrychowski (2021) is also credited.

## Files

- [Manuscript](docs/paper.tex) and rendered `docs/paper.pdf`.
- `lean/GoodForest/`: pure definitions, actual SimpleGraph leaf/connector proofs, binary path correspondence, explicit star-profile reduction.
- `lean/palomar/GoodForest/`: independent Challenge/Solution statements, Comparator configuration and metadata.
- `checks/solver.py`: exact rational solver, polynomial for marked degree at most two; explicitly exponential fallback for general degrees.
- `checks/verify.py` and `checks/verification.json`: independent exhaustive comparison with spanning trees.
- `SOURCE_AUDIT.md`: prior repository and literature findings.

## Reproduce

```sh
python checks/verify.py
python checks/solver.py < checks/example.json
python checks/static_audit.py
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
cd ../lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/GoodForest/comparator.json
```

## Verification scope

The independent checker passed **8,273 unweighted and 8,273 weighted graph/marking cases**, plus **86 set-cover families**. It enumerates actual spanning trees, independently of the connector algorithm.

The Lean proof drafts contain no admitted library or Solution proofs. **Lean compilation, kernel verification, the runtime axiom audit, Comparator and NanoDa were not run.** The Challenge has intentional statement holes. The manuscript's correspondence table identifies the exact finite graph statements, including actual component contraction, the exact `c−1` count, and weighted pruning. The greedy MST implementation, runtime bounds, complexity classes and refinement to the full BuildNT program are outside formal scope. Natural weights and thresholds are formalized; rational costs follow by common-denominator scaling.

## Remaining work

The static optimizer does not bound its repeated rebuilding cost over a full execution. It does not explain why the original implementation tends to generate good forests. These are the remaining dynamic and probabilistic parts of the source question. No Palomar submission or acceptance is claimed.
