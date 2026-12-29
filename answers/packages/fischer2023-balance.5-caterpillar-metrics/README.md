# When does distance to a caterpillar measure rooted tree balance?

The Colijn and Plazzotta root-rank and Euclidean histogram distances, the rooted partition distance and the rooted triplet distance satisfy the balance criteria. The absolute-sum histogram has tied maximizers at eight leaves. The unrooted split and quartet distances lose the distinction between the perfect four-leaf tree and the rooted caterpillar. [Manuscript](docs/paper.pdf)

Run `python checks/caterpillar.py` for exact shape enumeration and relative-labelling searches. The verification report specifies the histogram bounds, binary height and triplet calculations, and root suppression checked in Lean. [Proof scope](docs/REPORT.md) · [Source archive](palomar-source.zip)
