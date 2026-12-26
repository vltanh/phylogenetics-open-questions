# Good spanning forests in phylogenetic compatibility

**Claimed — question `fernandezbaca2019.3`, with a precise interpretation of “good”.** No positive fraction of marked leaves is universally guaranteed, even for rooted triples. Exact best-attainable binary forests can be maintained throughout BuildNT in `O(M log² M)` total time. General exact optimization is NP-hard.

## Results and attribution

- For an independent marked set `S`, permitted internal marked sets `B` are exactly those for which `G[(V−S)∪B]` is connected. This gives exact cardinality and nonnegative-weight objectives.
- If marked vertices have degree at most two, quotient the components of `G−S` and solve a weighted minimum spanning tree. The maximum number of marked leaves is `|S|−components(G−S)+1`. The solver returns an actual witnessing tree.
- Common-anchor Set Cover incidence graphs are initial display graphs of **compatible rooted-star profiles**. Static optimization is NP-hard even when each input star has at most four children. This bounds the input-tree outdegree, not the maximum degree of the display graph.
- Compatible rooted triples force **zero marked leaves at every nonterminal batch**. Their IDPP columns have two ones and a zero, so the PPSS preprocessing retains them.
- For binary profiles, weighted internal-root cost is exactly a spanning-forest edge cost plus a fixed constant. Each edge cost changes once before deletion. A constant-size gadget converts all updates to deletions, and the published HDT decremental MSF theorem gives **`O(M log² M)` total online maintenance**, including initialization.

The generic leaf/connectivity characterization is **prior work**: Rahman–Kaykobad (2005), restated by Li–Toulouse (2006), Theorem 1.3. The common-anchor Set Cover reduction is **the same known reduction** as Li–Toulouse Theorem 2.1. This package supplies their explicit phylogenetic application, the binary snapshot and online maintenance reductions, a static implementation, and matching graph proof drafts. No novelty is claimed for those general graph results. The dynamic runtime is the established Holm–de Lichtenberg–Thorup (2001), Theorem 6, applied to the new monotone encoding. The later optimal linear-time IDPP algorithm of Bernardini–Bonizzoni–Gawrychowski (2021) is also credited.

## Files

- [Manuscript](docs/paper.tex) and rendered `docs/paper.pdf`.
- `lean/GoodForest/`: pure definitions, actual SimpleGraph leaf/connector proofs, binary path correspondence, explicit star-profile reduction.
- `lean/palomar/GoodForest/`: independent Challenge/Solution statements, Comparator configuration and metadata.
- `checks/solver.py`: exact rational solver, polynomial for marked degree at most two; explicitly exponential fallback for general degrees.
- `checks/verify.py` and `checks/verification.json`: independent exhaustive comparison with spanning trees.
- `checks/verify_dynamic.py` and `checks/dynamic-verification.json`: 700 weighted monotone snapshots and 100 rooted-triple families. This rebuilds static MSFs for verification; it is not an implementation of the published decremental structure.
- `SOURCE_AUDIT.md`: prior repository and literature findings.

## Reproduce

```sh
python checks/verify.py
python checks/verify_dynamic.py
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

The Lean proof drafts contain no admitted library or Solution proofs. All 26 Solution targets passed the pinned Lean build and standard axiom audit. Comparator and NanoDa remain unrun. The Challenge has intentional statement holes. The manuscript's correspondence table identifies the exact finite graph statements, including actual component contraction, the exact `c−1` count, and weighted pruning. The actual parent-edge cost bridge, weighted forest objective and minimizer equivalence, copy costs and monotone-copy sets are formalized. The simple-gadget cut/contraction proof, BuildNT lifecycle, published MSF runtime and complexity classes are paper arguments; program refinement is outside formal scope. Natural weights and thresholds are formalized; rational costs follow by common-denominator scaling.

## Precise scope

“Good” was informal in the source. The claimed results settle positive-fraction existence negatively and give efficient exact binary maintenance; they do not assert a numerical threshold chosen by the original authors. The total HDT(0) scan bound (`fernandezbaca2019.1`) and empirical explanation (`.2`) are separate questions and are not claimed solved. No practical speed improvement or external Palomar submission is claimed.
