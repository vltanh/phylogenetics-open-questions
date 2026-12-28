# Counting affine gaps across an alignment boundary

**Literature for Gotoh's profile question.** Gotoh asked how to avoid checking each pair of rows when updating the exact gap count for algorithms C and D. His 1994 generalized profiles answered the question. Starrett gives the linear scan of previous-shape blocks for an appended column. The number of states required for exact path optimization is a separate issue. [Gotoh 1993, Figure 1 and p. 369](https://doi.org/10.1093/bioinformatics/9.3.361) · [Gotoh 1994](https://doi.org/10.1093/bioinformatics/10.4.379) · [Starrett, §8.2.2](https://www2.cs.arizona.edu/~kece/papers/KS03.pdf#page=83)

**Claimed for Starrett's midpoint composition question.** Given the ending and starting shapes of two partial alignments on a total of N rows, count the gap openings charged twice when the sides are scored independently. The former direct test examines every cross-group row pair. Strict dominance counting computes the same answer in O(N log(2+N)) time per supplied pair of shapes. It includes all projected leading and trailing gap runs and supports products of nonnegative integer row weights. For one column the same reduction gives the known linear bound when the previous shape supplies row order. [Starrett, §8.2.4](https://www2.cs.arizona.edu/~kece/papers/KS03.pdf#page=86) · [Starrett, §10.2](https://www2.cs.arizona.edu/~kece/papers/KS03.pdf#page=111) · [Draft paper](docs/paper.pdf)

Give each row its distances to the nearest letter on either side. Two rows contribute their product weight exactly when both distances are strictly smaller for the same row. Ties exclude pairs that meet at a two-letter column or lack a letter on a whole side. Discarding double-gap columns separately in each pair preserves its true boundary direction. Sorting, stable rank partition and a two-pointer scan count both orientations. The number of candidate shapes and the number of shape pairs the midpoint search tests still enter the total running time. Reading complete matrices to obtain boundary ages also costs time. The paper states the input assumptions and the arithmetic cost model. [Paper source](docs/paper.tex) · [Reference implementation](checks/profile_join.py)

## Prior work

The question catalogue already points to Gotoh (1994) and to the NP-completeness result of Kececioglu and Starrett (2004). The repository's related Gotoh draft concerns distinct shapes in the unpruned search. Searches of the question catalogue, drafts and historical PRs, and searches for subsequent exact shape compositions, gap continuations, midpoint corrections and dominance counting turned up the linear one-column rule and the dissertation's direct quadratic midpoint test. We found no subsequent source applying a subquadratic count to this specific two-shape test. The geometric algorithm is classical. The contribution claimed here is its exact reduction from complementary alignment boundaries, with a checked work bound. [Related repository draft](https://github.com/vltanh/phylogenetics-open-questions/tree/main/answers/packages/gotoh1993.1-unpruned-onehot) · [Kececioglu and Starrett](https://doi.org/10.1145/974614.974626) · [Bentley](https://doi.org/10.1145/358841.358850)

## Reproduction and Palomar

Run the following from this standalone question directory. Lean and Mathlib are pinned to v4.36.0.

```sh
python3 checks/verify.py
tectonic docs/paper.tex
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/GapJoin/comparator.json
```

The [test](checks/verify.py) scores raw concatenated columns independently. It checks 7,225 exhaustive pair joins, 10,658 exhaustive weighted-group joins, eight sign and tie fixtures, and 3,000 seeded random joins. The [Lean audit](lean/scripts/Audit.lean) passed on all 175 declarations in the library and Solution. The ten [Challenge statements](lean/palomar/GapJoin/Challenge.lean) correspond to the four paper theorems and passed sandboxed Comparator with Lean, NanoDa and con-ron. Their proofs are in [Sweep](lean/GapJoin/Sweep.lean), [Dominance](lean/GapJoin/Dominance.lean), [Join](lean/GapJoin/Join.lean), [Main](lean/GapJoin/Main.lean) and [Column](lean/GapJoin/Column.lean). The work count covers recursion nodes, partitions and merge inspections. Comparison-sort preparation uses the standard mergesort bound.

The question directory is the root of the standalone package. Registry paths are `lean` for Lake, `lean/palomar/GapJoin/comparator.json` for Comparator and `lean/palomar/GapJoin/formalization.yaml` for metadata. [Apache license](LICENSE) · [Provenance](docs/CREDITS.md) · [Metadata](lean/palomar/GapJoin/formalization.yaml)
