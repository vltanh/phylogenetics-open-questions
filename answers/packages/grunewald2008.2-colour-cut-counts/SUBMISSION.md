# Palomar draft package

Extract `submission.zip` to an independent directory. The project in `lean/` pins the toolchain and dependencies. Challenge and Solution use the same definitions and statement interfaces. All eleven Solution proof bodies are unfinished. Lean elaboration and Comparator were deferred.

| Declaration in `ColourCutCountsChallenge` | Manuscript correspondence |
| --- | --- |
| `binary_display_iff_legal_cuts` | Lemma 1 colour-cut criterion from split compatibility and binary resolution |
| `crossed_colour_polynomial` | Lemma 2 a colour’s Boolean cut indicator |
| `rank_layer_counts_disjoint_joins` | Theorem 3 filtered Möbius rank layer |
| `enumerate_valid` | Theorem 3 legal ordered hierarchy representation |
| `ordered_count_split` | Theorem 3 child partition count |
| `orientation_bit_count` | Theorem 3 independent binary choices at internal vertices |
| `transform_adjoint` | Theorem 4 transpose identity for subset transforms |
| `cluster_occurs_at_most_once` | Theorem 4 multilinear cluster property |
| `coefficient_counts_hierarchies` | Theorem 4 unit-weight coefficient interpretation |
| `forced_splits_in_all_displayers` | Theorem 5 forced split property under binary refinement |
| `count_preserved_by_bijection` | Theorem 6 parsimonious transfer |

The draft abstracts tree display into complete, pairwise-compatible split families for the cut lemma. It encodes explicit ordered hierarchies for the finite counting theorem. The implementation evaluates these counts through rank layers, with the reverse circuit, operation bounds and hardness class arguments given in the manuscript.

[Lean toolchain](lean/lean-toolchain) · [Lake manifest](lean/lake-manifest.json) · [Comparator](lean/palomar/ColourCutCounts/comparator.json) · [Palomar metadata](lean/palomar/ColourCutCounts/formalization.yaml)
