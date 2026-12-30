# Identifying ancestral placement in an oriented block model for unaligned sequence pairs

**Claimed answer to `cartwright2009.3`** · AI reviewed and Lean verified

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Formal scope](lean/palomar/OrientedBlocks/formalization.yaml)

[Cartwright](https://doi.org/10.1093/molbev/msn275) asks for a derivative
of SMUVE that separates insertions from deletions and estimates ancestral
placement. The cycle model assigns independent private insertions after
each shared ancestral opportunity. A first-letter contrast isolates private
suffixes. With a known count law charging positive counts and any dependence
in jointly retained letters, the full pair distribution determines all
block parameters, frequencies and the shared letter law. Equal branches
and deterministic or overlapping positive length laws are allowed.

Shared positive event clocks determine fractional placement. A known
substitution calibration gives absolute branch times and rates in its units.
A length-only inverse covers unequal survivals and variable deletion lengths.
For geometric counts, a phased recurrence computes likelihood and directed
event totals. Finite probability fits on compact identified models converge
under coordinatewise frequency convergence.

[Sources](docs/SOURCES.md) · [Assumptions and scope](docs/FORMAL_SCOPE.md) · [Credits](docs/CREDITS.md)

## Verification

The [Challenge](lean/palomar/OrientedBlocks/Challenge.lean) imports shared
definitions. Its placeholders are the statements to check. The
[Solution](lean/palomar/OrientedBlocks/Solution.lean) calls the proofs in
[the library](lean/OrientedBlocks). The [Comparator configuration](lean/palomar/OrientedBlocks/comparator.json)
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

The checks compare exact phased likelihoods and marked recurrences with
direct enumeration. They recover private emission probabilities, verify
shortest-length mixtures and exercise the length-only inverse. Python 3.11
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
sources for the question and the related results on ancestral sequence models.
