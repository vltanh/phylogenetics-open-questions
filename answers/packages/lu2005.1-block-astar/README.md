# Exact A-star alignment under ordered Hamming-tolerant bands

The algorithm answers [Lu and Huang's A-star question](https://doi.org/10.1093/bioinformatics/bth468)
for ordered gapless bands with a separate Hamming allowance in each row.
It searches alignments with induced-pair affine scoring, using exact
constrained pair suffix optima as a consistent heuristic.

Greedy prefix and suffix placements give the coordinate intervals in
each layer. If $R$ is the largest total corridor width at a layer,
the number of states in a layer is bounded by $2^R(R+1)^R$. A band
resets all pair modes, so the rank assignments involve the rows that
can move in that layer. The bound yields fixed-parameter time and space
in $R$. Speed and memory use on biological inputs remain open.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](docs/SOURCES.md) and [Lean scope](docs/FORMAL_SCOPE.md)
- [Rational Python implementation](checks/astar.py) and
  [literal projection checks](checks/check_projection.py)
- [Standalone Palomar source](submission/palomar-source.tar.gz)
  and [checksum](submission/palomar-source.sha256)

The Python model takes ungapped row strings and nonempty ungapped motif
strings. `Costs` accepts positive rational gap penalties and a table of
ordered symbol pairs with rational substitution costs. Entries outside
the table use the supplied default match and mismatch cost. The row
projection uses input row order.

Run the checks from this directory.

```sh
python3 -B checks/verify.py
python3 -B checks/check_projection.py
python3 -B checks/package.py --check
```
