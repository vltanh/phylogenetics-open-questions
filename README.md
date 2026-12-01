# When does distance to a caterpillar measure rooted tree balance?

Question `fischer2023-balance.5`. The answer depends on the metric. The Euclidean node-label histogram, rooted partition quotient and rooted triplet quotient all satisfy the balance criteria. The absolute-sum histogram and the root-suppressed split and quartet metrics do not. [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source and check report](docs/REPORT.md) · [Credits](docs/CREDITS.md).

Run `python checks/caterpillar.py` for exact arithmetic and independent relative-labelling searches. The Lean draft has twelve explicit implementation proof holes. Compilation is deferred.
