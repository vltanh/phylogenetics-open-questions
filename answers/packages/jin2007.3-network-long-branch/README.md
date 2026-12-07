# Long-branch attraction with one transfer on a known tree

Draft answer to [`jin2007.3`](../../../questions/jin2007.3.json). The correct
backbone and one-transfer budget are given to the exact softwired
parsimony solver. On an open set of CFN and Jukes–Cantor parameters, every
optimal network displays an incorrect split grouping the two long branches.
The true network displays two different quartet splits with positive
switching probabilities. The result also holds for arbitrary fixed-length
blocks when one switching generates a block and one displayed tree scores it.

The executable checks use abstract finite alphabets and compare the split
formula with exact Sankoff scores, binary flip enumeration and an
independent copy-forest law. An independent multinomial evaluation checks
the block score gap.

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](docs/SOURCES.md) and [credits](docs/CREDITS.md)
- [Pinned Lean and standalone archive](SUBMISSION.md)

```sh
python -B checks/verify.py
python -B checks/verify_independent.py
```
