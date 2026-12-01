# Minimum-Colless tree shapes and dyadic entropy

Fischer et al. ask for the number of unlabelled rooted binary tree shapes minimizing the Colless index. The earlier catalogue manuscript gives an all-size closed formula. Theorem 1 of this manuscript gives a positive formula whose coefficients count admissible branching patterns with occupied levels. Theorems 2, 4 and 5 study the multiplicity at a fixed dyadic fraction of a growing skeleton. They give a convergent entropy, certified numerical bounds and an endpoint behavior distinct from the Takagi curve for the minimum score. [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [earlier catalogue manuscript](https://github.com/vltanh/phylogenetics-open-questions/tree/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/drafts/fischer2023-balance.21-colless-minimizer-count)

| Catalogue question | Assessment proposed in this package |
|---|---|
| fischer2023-balance.21 | Claimed. The positive formula covers every positive leaf count. The earlier catalogue formula is credited separately. |
| fischer2023-balance.24 | Claimed by equivalence. The corrected index has the same minimizing shapes for each leaf count. |
| coronado2020.2 | Partial. The dyadic entropy is positive in the interior and its endpoint asymptotic differs from Takagi's. Extension to general real proportions, regularity and fractal dimension remain open here. |

Coronado et al. give the root-partition recurrence in Proposition 4 and the connection between the minimum score and Takagi's function in Corollary 4. The count questions appear in Chapters 12 and 13 of Fischer et al.'s survey. The leaf-labelled problem in Remark 3 is treated in a different package. [Coronado et al.](https://doi.org/10.1007/s00285-020-01488-9) · [survey](https://doi.org/10.1007/978-3-031-39800-1) · [labelled count](https://github.com/vltanh/phylogenetics-open-questions/pull/676)

## Reproduction

Run the self-contained Python checker in the package directory with `python3 checks/check.py`. Its function `perfect_core_row(m, k)` returns each exact count for one row of Theorem 4. The proof gives both entropy bounds from one row. Build the PDF with `tectonic -X compile docs/paper.tex`.

The Lean draft contains 14 explicit implementation proof holes. Lean, Comparator and the axiom audit were deferred. The package includes the source bridge, Lean project, Challenge, Solution, Comparator configuration and Palomar metadata. [Source and verification notes](docs/AUDIT.md) · [implementation](lean/CollessCore/Results.lean) · [Palomar files](lean/palomar/CollessCore)

To run formal checks in an environment with the pinned Lean toolchain, enter the `lean` directory and run the following commands. Completing the implementation proofs is necessary for a clean axiom audit.

~~~sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/CollessCore/comparator.json
~~~
