# Long-branch attraction with one transfer on a known tree

Draft answer to [`jin2007.3`](../../../questions/jin2007.3.json). The correct
backbone and one-transfer budget are given to the exact softwired
parsimony solver. On an open set of CFN and Jukes–Cantor parameters, every
optimal network displays an incorrect split grouping the two long branches.
The true network displays two different quartet splits with positive
switching probabilities. The result also holds for arbitrary fixed-length
blocks when one switching generates a block and one displayed tree scores it.

The standalone exact checks cover the twelve directed pendant-edge transfers,
both substitution alphabets, 160 random binary mixture margins and
the linked-block expectations through twelve sites in the concrete example.

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](docs/SOURCES.md) and [credits](docs/CREDITS.md)
- [Pinned Lean and standalone Palomar archive](SUBMISSION.md)

Run `python3 checks/verify.py` for the synthetic rational checks. Eight theorem
proofs remain unfinished. Lean and Comparator compilation were deferred.
