# Multicopy quartet inference with ASTRAL-X

**Claimed answer to `astral-x.3`** · AI reviewed and Lean verified

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Formal scope](lean/palomar/MulticopyScoring/formalization.yaml)

[ASTRAL-X](https://doi.org/10.64898/2026.07.31.742122) can use the
[ASTRAL-Pro](https://doi.org/10.1093/molbev/msaa139) per-locus quartet
objective on rooted, tagged multicopy gene trees. Adjacent copies in leaf
order supply sparse corrections at their least common ancestors.
Each tripartition takes linear work in the total number of leaves after
preprocessing. Eligible exterior species propagate across speciations.
A duplication passes down its existing exterior unchanged.

A complete guide at every speciation retains the split between its child
species sets. This yields a search graph even when no family covers every
species. The optimum is exact over trees represented by the graph.
The choice of representatives and the completion of missing taxa can
influence the search space. Only actual family observations affect weights.

## Run the example

Use Python 3.11 or later from this directory.

```sh
python3 -B code/infer.py examples/tagged.nwk
python3 -B code/infer.py examples/copies.nwk --mapping examples/mapping.tsv --infer-tags
python3 -B code/infer.py examples/tagged.nwk --transitions examples/transitions.json
```

The example gives an `equivalence_quartet_score` of 3. An optimal
`species_tree` is `((A,B),(C,(D,E)));`. Trees can tie.
The implementation reads semicolon-separated, rooted binary Newick
with plain unquoted labels. Branch lengths are ignored. A tab-separated
mapping assigns gene labels to species. Unmapped labels name their own
species. Use at least four observed species across the input.

- Label duplications `D`. A label `S` or an unlabelled join means speciation.
  Overlapping child species at a speciation trigger an error. A duplication
  with disjoint children is allowed.
- `--infer-tags` ignores internal labels and marks exactly the vertices
  with child overlap as duplications. This heuristic can miss duplications
  after differential loss. The correctness results concern fixed valid
  tags. The statistical interpretation requires the hypotheses in the paper.
- The default builds a local graph from complete guides, without a seed.
  Each record of `--transitions` is a JSON pair of nonempty disjoint child
  clusters. Each cluster is a list of species.
- `--clusters` takes a JSON list of allowed clusters, including singletons
  and the full set automatically. `--seed-complete` adds clusters from
  complete single-copy families with only speciation tags. These options
  use all valid splits among the supplied clusters. A graph without a
  complete decomposition is rejected.

## ASTRAL-X CPU path

The [Java adapter](code/MulticopyBridge.java) uses the native
[DPTable](https://github.com/aaniksahaa/ASTRAL-X/blob/bca7c23a26a60ca04cbc344a6396054828f1e458/src/astralx/dp/DPTable.java)
and [Inference](https://github.com/aaniksahaa/ASTRAL-X/blob/bca7c23a26a60ca04cbc344a6396054828f1e458/src/astralx/dp/Inference.java).
Python scores the local transitions and verifies the returned traceback.
The adapter checks exact transition identities against the guide graph.
It doubles each weight because native inference halves the total.
If the sum of doubled entries exceeds the signed 128-bit limit, use the
Python path. It has unbounded integers. The CPU prototype makes no GPU
or large-input performance claim.

Use JDK 17, paths to the upstream source trees in
[the pinned revisions](checks/upstream.json) and a writable directory
for temporary files. The optional
[ASTER export](https://github.com/chaoszhang/ASTER/blob/ddc3dc6b28b20cecfec18cede8c6247decc82b77/src/astral-pro.cpp)
test needs a C++17 compiler. Set `ASTRAL_X`, `ASTER` and `SCRATCH`
to the corresponding directories.

```sh
python3 -B checks/verify_native.py --astral-x "$ASTRAL_X" --aster "$ASTER" --scratch "$SCRATCH"
```

Omit `--aster "$ASTER"` to test the Java interface alone. For a reusable
classpath, build the adapter together with the pinned Java sources.

```sh
classes=$(mktemp -d -p "$SCRATCH" multicopy.XXXXXXXX)
find "$ASTRAL_X/src" -name '*.java' -print0 |
  xargs -0 javac --release 17 -encoding UTF-8 -d "$classes"
javac --release 17 -cp "$classes" -d "$classes" code/MulticopyBridge.java
python3 -B code/infer.py examples/tagged.nwk --native-classpath "$classes" --scratch "$SCRATCH"
```

## Verification

Lean proves the labelled statements about signed events, exterior sets,
the explicit slot counts, guide coverage, constrained optimality, native
scaling, class margins and finite detection probabilities.
The geometry of quartet classes and the pure-model agreement property use
ASTRAL-Pro. Offline LCA construction, graph unfolding, operation counts,
software and the model application are outside the Lean statements.

The [Challenge](lean/palomar/MulticopyScoring/Challenge.lean) imports shared
definitions. Its placeholders are the statements to check. The
[Solution](lean/palomar/MulticopyScoring/Solution.lean) calls the proofs in
[the library](lean/MulticopyScoring). The [Comparator configuration](lean/palomar/MulticopyScoring/comparator.json)
names the exports and permitted axioms. The audit follows transitive dependencies
and derives proof references for comparison with the paper.

Use the pinned Lean toolchain, the Mathlib cache, the Lean exporter, Comparator,
verified Con-Ron, NanoDa and `pdftotext`. The metadata check uses the packages in
[checks/requirements.txt](checks/requirements.txt). From this directory run

```sh
python3 -B checks/catalogue.py --schema
python3 -B checks/check_package.py
python3 -B checks/verify.py
python3 -B checks/verify_local.py
(cd lean && lake exe cache get && lake build)
python3 -B checks/comparator.py
python3 -B checks/check_routes.py
```

The tests compare the signed passes with explicit sets, enumerate leaf
quartets and compare constrained optima with exhaustive search over
small binary trees. The native test checks transition completeness,
signed integer range and traceback, including scores beyond 64 bits.
The TeX source builds with
Tectonic. The route check compares paper references with dependencies
generated from the current Lean proofs.

The [source archive](palomar-source.zip) excludes build products and its own
checksums. To verify the outer package run

```sh
python3 -B checks/build_archive.py --check
sha256sum -c MANIFEST.sha256
```

## Credits

The-Anh Vu-Le directed the research. AI assistance covered mathematical
development, Lean, implementation, and review. The manuscript identifies the
sources for the search graph, per-locus score and offline LCA algorithm.
