# The minimum history for exact affine gap scoring in multiple alignment

**Literature** for the 1998 affine-search question. **Claimed** for the complete-continuation characterization below. Kobayashi and Imai asked how to extend their A* algorithms for linear gap costs to affine scoring. Reinert, Stoye and Will published an exact A* implementation for the quasi-natural convention in 2000. For natural gap costs, Altschul analyzed the state-space growth, and Kececioglu and Starrett used ordered row partitions to count gap openings exactly. [Original question](https://doi.org/10.11234/gi1990.9.120) · [Reinert, Stoye and Will](https://doi.org/10.1093/bioinformatics/16.9.808) · [Altschul](https://doi.org/10.1016/S0022-5193(89)80196-1) · [Starrett, §5.1](https://www2.cs.arizona.edu/~kece/papers/KS03.pdf)

Consider any number of identical two-character strings, with every row halfway through its input. Every ordered partition is attainable as the ordering of the rows' most recent advances. To tell two such partitions apart, ask for the incremental score of advancing a single row and then all the others. One of these complete continuations always distinguishes them. Thus a predictor of exact natural affine scores needs one state per ordered partition even at this single coordinate. The same number suffices at every prefix, on strings of arbitrary lengths. The lower bound uses a common positive opening cost and allows consecutive opposite-direction gaps. It measures distinguishable history states across prefixes.

The [paper](docs/paper.pdf) gives the proof and maps its seven theorems to twelve Lean declarations. The [TeX source](docs/paper.tex), [Lean library](lean/AffineHistory/Main.lean) and [Palomar submission files](lean/palomar/AffineHistory/) accompany it.

## Reproduction

From this question directory, the following commands run the verified Lean package.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/AffineHistory/comparator.json
```

Lean and Mathlib are pinned to v4.36.0. The audit checked 201 declarations. The twelve Challenge statements passed Comparator with Lean, NanoDa and con-ron. Challenge proofs are intentional holes. The library and Solution use only standard Lean axioms.

The [A* implementation](checks/align.py) returns an optimal alignment and its cost for short tuples of strings. Each pairwise suffix estimate takes its current gap direction as input. The [independent test](checks/verify.py) exhaustively enumerates alignments, strips double gaps separately for each pair, and checks both the reported optimum and the witness on 1,033 cases. Lean proves that the conditioned pairwise recurrence attains the exact minimum, that the summed estimate satisfies the one-column consistency inequality, and that it bounds every alignment’s true natural projection cost. Each branch of the Python suffix table is the corresponding minimum in the Lean recurrence. The Python queue and traceback have been exercised by the independent test. [Estimator proofs](lean/AffineHistory/Heuristic.lean)

```sh
python3 checks/align.py ab aba ba
python3 checks/verify.py
tectonic docs/paper.tex
```

## Prior-work check

The catalogue search covered `kobayashi1998.1`, the related [linear-cost projection package](https://github.com/vltanh/phylogenetics-open-questions/tree/main/answers/packages/kobayashi1998.2-metric-projection-bounds), and the titles and descriptions of open and historical PRs. The latter package addresses the authors' separate question about better estimates. Searches on November 30, 2026 covered affine A* alignment, natural versus quasi-natural gap penalties, ordered-partition shapes and the minimum memory required for exact gap scoring. The sources above give both the scoring convention and its history representation. Starrett also treats worst-case shape counts when merging two existing alignments. We did not locate the two-column, fixed-endpoint distinguishability proof in these sources. The claim here concerns this precise theorem and witness. [Kececioglu and Starrett](https://doi.org/10.1145/974614.974626) · [Starrett, Chapters 5 and 6](https://www2.cs.arizona.edu/~kece/papers/KS03.pdf)

## Palomar

This question directory is a standalone submission source tree. Its [root license](LICENSE), manuscript, [Lake project](lean/) and [metadata](lean/palomar/AffineHistory/formalization.yaml) are included. For a standalone Git commit, split the entire question directory with `git subtree split`. Use the repository-relative paths `lean` for the project, `lean/palomar/AffineHistory/comparator.json` for Comparator and `lean/palomar/AffineHistory/formalization.yaml` for metadata. [Provenance](docs/CREDITS.md)
