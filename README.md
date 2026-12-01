# Four-point control of Yushmanov tours

**Claimed for makarenkov1997.1.** Makarenkov and Leclerc asked what their ordering rule means for dissimilarities beyond tree metrics. For every symmetric table, every choice of initial endpoints and every permitted resolution of ties, the closed tour returned by their ordering rule costs at most **OPT + (n−3)Δᵣ** on n ≥ 3 labels. Here r is the fixed anchor and Δᵣ is the largest gap between the two largest opposite-pair sums on any quartet containing r. OPT is the minimum closed-tour length on the same labels.

[Draft paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Challenge statements](lean/palomar/TourDefect/Challenge.lean) · [Upper bound and characterization](lean/TourDefect/Main.lean) · [Metric examples](lean/TourDefect/Blocks.lean)

On four labels the worst tour error is exactly the four-point gap. Thus all Yushmanov orders give minimum tours on every induced subset if and only if the table satisfies the four-point condition. The guarantee remains meaningful for signed entries and tables violating the triangle inequality. The greedy rule compares the distance differences in the source’s Algorithm 1. The tour closes in the original table. Its open-path representation uses centered weights and differs in cost by an order-independent constant.

For every positive m there is a metric of global slack one on 3m+1 labels with an admissible tour costing at least m more than optimum. This establishes linear growth in n. The best factor for each size above four remains open.

## Original question and prior work

Makarenkov and Leclerc define the rule in Section 3.1, show in Theorem 3.4 that its possible orders on an additive tree are the circular orders, and ask in Section 5 about its significance for other dissimilarities. The original paper was checked in full. [Makarenkov and Leclerc (1997)](https://doi.org/10.1090/dimacs/037/11)

Thuillard uses a root-based transform and a criterion measuring violations of Kalmanson inequalities for a fixed candidate order. The Students of the Graphs and Biological Networks Lab 2017 and coauthors examine circular orders and shortest Hamiltonian paths in circular decomposable metrics. A November 30, 2026 search of the catalogue, existing drafts, PRs in all states, the named papers and literature on Yushmanov orders, tour errors and approximate ultrametricity found related results on exact orders and fitting. We found no prior bound for all greedy choices with this anchored four-point slack or the hereditary converse. [Thuillard (2008)](https://pmc.ncbi.nlm.nih.gov/articles/PMC2614196/) · [The Students of the Graphs and Biological Networks Lab 2017 et al. (2018)](https://doi.org/10.1007/s00285-017-1197-3)

## Verification and Palomar

Lean and Mathlib are pinned at v4.37.0-rc1. The axiom audit checked 167 declarations. Sandboxed Comparator accepted all eight statements with Lean, NanoDa and con-ron. The independent enumerator tested all 729 signed four-label tables on three weights, and all 1,024 five-label metrics on weights one and two. It evaluated 57,360 admissible anchored runs against exhaustive tour optima.

```sh
(cd docs && latexmk -pdf paper.tex)
python3 checks/verify.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/TourDefect/comparator.json
```

The standalone package uses project path `lean`, comparator path `lean/palomar/TourDefect/comparator.json`, and metadata path `lean/palomar/TourDefect/formalization.yaml` from the package root. [Registry metadata](lean/palomar/TourDefect/formalization.yaml) · [Credits](docs/CREDITS.md) · [Apache-2.0 license](LICENSE)
