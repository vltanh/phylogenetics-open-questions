# Exact ABBA–BABA calibration under diploid viability selection

**Partial — `durand2011.1` (Durand et al., 2011).** This package characterizes an explicit deterministic selection model. It does not solve the full problem of selection, drift, linkage, and D statistics.

The sister populations have the same initial derived-allele frequency at each locus. One sister undergoes diploid viability selection with positive relative fitnesses `(a,h,b)` for `AA,AB,BB`. Across **arbitrary finite initial-frequency spectra**, the population contrast (the ratio of expected counts) has exactly these attainable values:

- If `h² ≠ ab`, the open interval between `(h−a)/(h+a)` and `(b−h)/(b+h)`.
- If `h² = ab`, the single value `(h−a)/(h+a)`.

Thus **multiplicative fitness is necessary and sufficient for frequency-spectrum-independent D calibration**. For any finite sequence of multiplicative selection episodes, let `R` be the product of their allele-odds multipliers. Then `D*=(R−1)/(R+1)`. Every contrast in `(-1,1)` is possible without migration. A locuswise inverse-odds correction has zero expected score for arbitrary dominance, and the independent informative-locus likelihood is exact at any sample size.

If both sisters undergo multiplicative selection, with cumulative multipliers `R1,R2`, the same arbitrary-spectrum result gives `D*=(R2−R1)/(R2+R1)`: equal cumulative selection cancels exactly.

The full **two-sister one-episode classification** is also exact: for arbitrary positive diploid fitness triples in the two sisters, the contrast is spectrum-independent if and only if the triples are proportional or both are multiplicative. Agreement of their ABBA/BABA odds at just three interior frequencies `1/4,1/2,3/4` certifies the universal property.

Selection bias and multiplicative fitness are established concepts. The proposed contribution is the precise D-specific interval, characterization, cumulative calibration, and correction in this restricted model. See the [literature and repository audit](RESEARCH.md). This question was previously screened in another package's literature notes; no earlier original theorem package on this question was found across the audited refs.

## Deliverables

- [Draft paper](docs/paper.pdf), with [LaTeX source](docs/paper.tex).
- [Definitions](lean/DSelection/Defs.lean) and [proof draft](lean/DSelection/Main.lean).
- [Exact independent checks and tail calculator](checks/verify.py).
- [Palomar Challenge](lean/palomar/DSelection/Challenge.lean), [Solution](lean/palomar/DSelection/Solution.lean), [configuration](lean/palomar/DSelection/comparator.json), and [metadata](lean/palomar/DSelection/formalization.yaml).
- [Submission instructions](SUBMISSION.md).

## Verification status

The proof draft has been source-reviewed and aligned with every numbered paper result. Exact Python checks derive sampling probabilities independently by enumerating selected diploid genotypes. Static checks compare Challenge and Solution signatures and shared definitions. **No Lean compilation, kernel check, Comparator, NanoDa, or external submission has occurred.** The only intentional `sorry` declarations are Challenge targets. Mathematical claims remain self-assessed and subject to review.

The paper explicitly distinguishes `D*`, a ratio of expected counts, from the finite-sample ratio. The finite-locus likelihood requires independent sampling across loci. The correction requires known initial frequencies and selection parameters; it is not an empirical cure with unknown nuisance parameters.

## Reproduce

```sh
python3 checks/verify.py
python3 lean/scripts/check_package.py
cd docs && latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
cd ../lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/DSelection/comparator.json
```

Lean/Mathlib and transitive dependencies use the reference package's pinned `v4.37.0-rc1` project. The Challenge imports only Mathlib; its definitions are copied exactly from the definitions module. The Solution proves the exact same targets through the implementation library.

## What remains open

General selected genealogies; unequal initial sister frequencies induced by drift; linkage and selection across loci; unknown-fitness calibration; and selection-versus-migration inference from complete genomic data. The original question remains **Partial**.

## Credits

The-Anh Vu-Le directed the research. OpenAI Codex wrote the mathematical draft, Lean source, computational checks, and packaging. No person has reviewed the proof line by line. Apache-2.0, under the repository license.
