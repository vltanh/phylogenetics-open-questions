# Palomar package

Extract `submission.zip` to an independent directory. The project in `lean/` pins the toolchain and dependencies. Challenge and Solution use the same definitions. From the extracted package, run the pinned Lean build and transitive Solution audit.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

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

The cut lemma assumes pairwise split compatibility and resolution of the quartet. The forced-split conclusion assumes the intersection property over binary refinements and preservation of display when a tree is refined. The orientation and hardness declarations give finite cardinality identities. The unrooted topology bridges, composed reverse circuit, arithmetic bounds and complexity reductions are manuscript arguments.

[Lean toolchain](lean/lean-toolchain) · [Lake manifest](lean/lake-manifest.json) · [Comparator](lean/palomar/ColourCutCounts/comparator.json) · [Palomar metadata](lean/palomar/ColourCutCounts/formalization.yaml)
