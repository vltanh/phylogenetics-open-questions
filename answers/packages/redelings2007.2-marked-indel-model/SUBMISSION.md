# Palomar draft package

Extract `submission.zip` and use the pinned Lean project in `lean/`. The Challenge and Solution import the same definitions and use identical statement interfaces. Lean elaboration and Comparator were deferred. All nine Solution proof bodies currently contain `sorry`.

| Declaration in `MarkedIndelChallenge` | Manuscript correspondence |
| --- | --- |
| `word_detailed_balance` | Theorem 1 detailed balance under symmetric conductance |
| `fibre_step_powers` | Theorem 1 fibre projection for every number of discrete steps |
| `edit_preserves_annotation_equivalence` | Theorem 2 fresh and copy edits preserve equality of the two partitions |
| `split_preserves_annotation_equivalence` | Theorem 2 duplication of a row at a speciation |
| `uniformization_prefix_mass` | Theorem 3 local Poisson prefix mass |
| `product_retained_mass` | Theorem 3 exact total mass after a finite schedule |
| `posterior_enclosure` | Theorem 3 conditional error bounds |
| `same_observed_word_law` | Theorem 4 same visible law for arbitrary retained step counts |
| `copy_mass_fraction` | Theorem 4 fixed fraction of copies in a mixture of retained step counts |

The finite proof draft encodes the concrete edits and speciation as list operations. Statement 2 covers powers of lumpable kernels, with the matrix exponential and tree pruning consequences in the manuscript. Statement 5 applies after uniformization, with the omitted-mass and full-state domination argument in the manuscript. The continuous toy process is represented before the Poisson summation by the indicated three-state step kernel. Independent copies on a tree, count bounds and tree-wide corollaries are documented in the paper.

[Lean toolchain](lean/lean-toolchain), [Lake manifest](lean/lake-manifest.json), [Comparator configuration](lean/palomar/MarkedIndel/comparator.json), [Palomar metadata](lean/palomar/MarkedIndel/formalization.yaml).
