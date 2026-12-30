# Pairwise distances can hide an alternative local genealogy

**Partial answer to `tria2010.1`** · AI reviewed and Lean verified

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Formal scope](lean/palomar/PairwiseAmbiguity/formalization.yaml)

[Tria, Caglioti, Loreto and Pagnani](https://doi.org/10.1093/molbev/msq154)
ask how to identify sources and effects of nonadditivity. A single
stationary uniform equal-input tree and a mixture on distinct topologies
can agree on every pair distribution. The second topology can be either
prescribed nearest-neighbor interchange. A rational construction works
at every sufficiently small positive alternative weight. Both alternatives
explain common open sets of nonadditive corrected metrics.

For binary quartets all proper marginals agree. The fourth sign moment
increases by more than half the mixing weight times its original value.
Under independent sites, one aggregate Hamming count matrix cannot yield
a consistent test. The sum of errors stays above a positive constant
at every sample size. A single extra count, the number of all-plus
patterns, permits a test with exponentially decaying error.

The finite testing proof works for arbitrary vectors of summed nonnegative
integer features on a fixed finite alphabet with strictly positive laws.
It pairs central histograms with identical observations. This separates
the effects of equal and unequal means without a local limit assumption.
A [companion calculation](docs/Gaussian.md) gives the limiting optimal
risk for Hamming counts.

The quartet construction permits arbitrary positive unclocked branch
lengths. [Matsen, Mossel and Steel](https://doi.org/10.1007/s11538-007-9293-y)
give split-union recovery under a molecular clock. General attribution
for dependent sites, arbitrary transfer histories or nonstationary channels
remains open.

## Verification

The numbered results cover finite channels, quartet inversion, rational
weights and perturbations, the fixed-attachment graft, binary hidden-state
laws and tests on product samples. The tree-path interpretation of general
grafts, executable implementations and the Gaussian calculation are
outside Lean.

The [Challenge](lean/palomar/PairwiseAmbiguity/Challenge.lean) imports shared
definitions. Its placeholders are the statements to check. The
[Solution](lean/palomar/PairwiseAmbiguity/Solution.lean) calls the proofs in
[the library](lean/PairwiseAmbiguity). The [Comparator configuration](lean/palomar/PairwiseAmbiguity/comparator.json)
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

The tests compare rational pair vectors, recovered edge squares,
hidden-state probabilities, proper marginals and grafts. They check
strict metric overlap, enumeration of histogram masses, grid matching
and the exact optimal error for a small count experiment. Python 3.11
or later suffices for the rational checks. The TeX source builds with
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
sources for the question and prior results on phylogenetic mixtures.
