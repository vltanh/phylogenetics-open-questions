# Multiplicative length under first-mode compression

**Claimed · kruskal1977.4.** Kruskal proposed that replacing an array's first input mode of dimension `I` by one of dimension `M` can always save at least `I−M` active multiplications. Three identical nonzero slabs disprove the inequality. The output is `(x₁+x₂+x₃)y`, computable in one multiplication. With `M=1` the proposed saving is two. The displayed inequality and its explicit removal of the nondegeneracy assumption are on p. 110. [Original question](https://doi.org/10.1016/0024-3795(77)90069-6) · [Author's annotated copy](https://three-mode.leidenuniv.nl/pdf/k/kruskal19771984laa.pdf) · [Draft paper](docs/paper.pdf)

## When the saving is possible

Let `d=I−M` and let `r` be the first flattening rank. The length counts multiplications in unrestricted division-free straight-line arithmetic over a field. A program can reuse any earlier product.

- With one scalar right input and any number of outputs, uncompressed length is exactly `r`. The compressed lengths attain every integer from `max(0,r−d)` through `min(r,M)`. The proposed saving is possible exactly when `r≥d`.
- With any number of right inputs, a full-row-rank compression can make all outputs free exactly when `r≤d`. In that range the proposed saving is possible exactly when the original length is at least `d`.
- Given a presentation with `R` products of separate left and right linear forms, one can kill the first `min(d,R)` terms. If such a presentation attains the unrestricted minimum `L`, the proposed saving is possible exactly when `L≥d`. For arrays with `r>d` whose optimal circuits require mixed products, the paper leaves the guaranteed saving open.

## Paper and Lean

| Manuscript | Compared declaration |
| --- | --- |
| Theorem 1, exact length | `length_eq_dimension` |
| Theorem 2, complete interval | `compression_spectrum` |
| Corollary 3, matrix representation and positive condition | `matrix_spectrum`, `length_bound_iff` |
| Corollary 4, real or arbitrary-field counterexample | `three_identical_slabs` |
| Theorem 5, arbitrary-array zero-cost contractions | `compress_to_zero_iff`, `conjecture_in_annihilable_range` |
| Theorem 6, separated presentations | `separated_compression`, `optimal_separated_iff` |

All numbered statements have Lean proofs. The project defines the initial register space from the input coordinates, constants and free linear combinations. Each gate can multiply any two available functions. Surjective linear maps implement first-mode compression. Corollary 3 converts them to full-row-rank matrices acting by ordinary matrix multiplication. [Paper source](docs/paper.tex) · [Formal definitions](lean/KruskalLength/Defs.lean) · [Palomar Challenge](lean/palomar/KruskalLength/Challenge.lean)

## Prior work

The November 30, 2026 search covered the question and draft catalogues, the archived research notes, open and closed PRs, Kruskal's 1977 paper and 1984 annotations, and work on rank immunity, tensor substitution and multiplicative complexity of bilinear systems. Kruskal's Corollary 2 assumes first-mode nondegeneracy and bounds tensor rank. Van Leeuwen and van Emde Boas's Lemma 3.1 concerns firm variables and a residual row rank. Classical substitution arguments remove terms from separated presentations. These are antecedents of the positive conditions here. The search found no prior publication explicitly resolving the displayed p. 110 conjecture. The separate rank-adjusted question on p. 109 is catalogue item `kruskal1977.3`. [Kruskal, pp. 109–110](https://three-mode.leidenuniv.nl/pdf/k/kruskal19771984laa.pdf) · [Van Leeuwen and van Emde Boas](https://ir.cwi.nl/pub/9458/9458D.pdf) · [Alexeev, Forbes and Tsimerman](https://doi.org/10.1109/CCC.2011.28)

## Reproduce the checks

From this directory, run the matrix enumeration and the Lean checks below. For a fresh Comparator replay, invoke Comparator from a clean copy with the pinned toolchain, Mathlib and bubblewrap available. The only proof placeholders are the nine independent Challenge goals. The audit checks 119 declarations. All nine targets passed sandboxed Comparator with Lean, NanoDa and con-ron. Direct enumeration checked 2,629 binary matrix and target-dimension cases.

```sh
python3 checks/verify.py
(cd docs && latexmk -pdf paper.tex)
cd lean
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/KruskalLength/comparator.json
```

The full question directory is a standalone Palomar source tree with its [Apache-2.0 license](LICENSE). Its project path is `lean`. Its repository-relative configuration and metadata paths are `lean/palomar/KruskalLength/comparator.json` and `lean/palomar/KruskalLength/formalization.yaml`. [Metadata](lean/palomar/KruskalLength/formalization.yaml) · [Credits](docs/CREDITS.md)
