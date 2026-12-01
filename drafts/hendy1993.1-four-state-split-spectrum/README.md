# Four-state site spectra from edge splits

**Literature · hendy1993.1**. Hendy and Penny asked how four-state character patterns relate directly to edge bipartitions. Steel, Hendy, Székely and Erdős gave a four-state spectral procedure in 1992. Székely, Erdős, Steel and Penny explicitly identified the question and gave an inversion pair in 1993. The group-based four-state answer predates this formalization. [Question](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions/hendy1993.1/README.md) · [1992 paper](https://doi.org/10.1016/0893-9659%2892%2990016-3) · [1993 inversion formula](https://doi.org/10.1016/0893-9659%2893%2990004-7)

The draft verifies the forward transform for arbitrary joint edge laws, its factorization for independent increments, and an inverse valid at every spectrum, including zero coordinates. It also identifies the information lost when taxon blocks are recorded without state names. A linear statistic is identifiable from the histogram exactly when its site score is constant within each equality-partition bin. Uniform averaging within each bin produces an identifiable score and fixes exactly the identifiable scores. Among individual four-state Fourier coordinates, exactly the total-mass coordinate is determined by the partition histogram for every strictly positive site law. The witness tables can differ by moving a single extra unit of mass between patterns in the same bin. This obstruction concerns unrestricted positive site laws. [Paper](docs/paper.pdf) · [TeX](docs/paper.tex)

| Manuscript | Lean result |
| --- | --- |
| Theorem 1(a,b), reference paths and cut identity | `path_bridge`, `cut_identity` |
| Theorem 2(a,b), joint and independent edge weights | `joint_transform`, `edge_product` |
| Theorem 3, inversion | `inversion` |
| Theorem 4, partition equality and alphabet permutations | `partition_iff_permutation` |
| Theorem 5, single-site observability | `observable_iff_zero` |
| Theorem 6(a–d), all linear statistics, bin evaluation, and averaging | `factors_iff`, `bin_evaluation`, `all_linear_statistics`, `bin_average_projection` |
| Theorem 7, strictly positive laws with identical partition histograms | `histogram_determines_iff` |

## Prior work and selection

The original question is in Section 7, p. 19. The relevant Fourier product and inverse are Theorems 2 and 3 of Székely, Steel and Erdős. Hendy, Penny and Steel discuss reconstruction under the three-substitution-type model. The proofs here use relative leaf states in the four-element group. General finite abelian group results and statistical reconstruction theorems are credited to the cited papers. [Original question](https://doi.org/10.1007/BF02638451) · [Fourier calculus](https://doi.org/10.1006/aama.1993.1011) · [Four-state reconstruction](https://doi.org/10.1073/pnas.91.8.3339)

A November 30, 2026 search checked the question catalogue, draft titles and sources, the workspace's algebraic phylogenetics catalogue, and open and closed PRs. Related packages treat algebraic independence of canonical binomials and inversion of positive split-parameter tables. The mathematical distinction here is the arbitrary joint four-state edge law and the characterization of what unlabelled site partitions measure. Equivariant-model literature also studies symmetries of pattern frequencies. [Canonical binomials](https://github.com/vltanh/phylogenetics-open-questions/tree/main/drafts/szekely1993.1-canonical-independence/) · [Positive split parameters](https://github.com/vltanh/phylogenetics-open-questions/tree/main/drafts/casanellas2007.4-positive-split-recovery/) · [Equivariant models](https://doi.org/10.1186/1748-7188-7-33)

## Verification and Palomar package

The [proofs](lean/FourState/Main.lean) cover every numbered manuscript result. The [independent Challenge, Solution, comparator configuration and metadata](lean/palomar/FourState/) use the pinned Lean and Mathlib project in [lean/](lean/). Lake built the project, the axiom audit passed for all 74 declarations, and sandboxed Comparator accepted all twelve targets in the Lean and NanoDa kernels. Only the independent Challenge contains proof holes. [Credits](docs/CREDITS.md)

Run from this directory, with the pinned toolchain and bubblewrap available.

```sh
python3 checks/verify.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/FourState/comparator.json
```

For Palomar the whole question directory is the standalone source tree, including its [root license](LICENSE) and manuscript. Use `lean` for the Lake project, `lean/palomar/FourState/comparator.json` for Comparator, and `lean/palomar/FourState/formalization.yaml` for metadata. Rebuild the manuscript with `tectonic docs/paper.tex`.
