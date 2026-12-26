# Exact affine-gap enumeration and parametric multiple alignment

The [manuscript](docs/paper.pdf) addresses the affine-gap extension
posed by Shibuya and Imai in Section 5. Each row pair is scored after
deleting columns with two gaps. The graph records the relative order
of the last residues, which preserves gap runs across deleted columns.
A separate counter keeps the original physical departure classes.
At fixed costs the method enumerates threshold-qualified alignments.
Its one-parameter optimum diagram includes every alignment tied at
a breakpoint.

- [Manuscript source](docs/paper.tex) and [source notes](docs/sources.md)
- [Exact Python implementation](scripts/affine_sp.py),
  [exhaustive checker](checks/verify.py) and [boundary oracle](checks/oracle.py)
- [Lean and Comparator scope](LEAN.md)
- [Standalone archive](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

Run from the package with Python 3.10 or later.

```sh
python3 -B scripts/affine_sp.py checks/example.json --interval 0 3
python3 -B scripts/affine_sp.py checks/departures.json --value 0 --epsilon 4 --global-baseline --list-alignments
python3 -B checks/verify.py
python3 -B checks/oracle.py
```

A score is a rational constant or a pair `[intercept, slope]`.
A gap run of length `r` costs `gap_open + r * gap_extend`.
The interval query yields open optimum cells and singleton endpoints
and breakpoints. A column mask is a positive integer with bit zero
denoting the first row. The optimum count includes distinct physical
alignments with equal cost lines.

The `reference` and `departures` fields select an exact departure
class. The unrestricted score baseline is available via
`--global-baseline` when listing at a fixed parameter.
Optional `pair_weights` follow lexicographic row-pair order.
The Python method `possible_columns` reports supported coordinate
and mask pairs. The lifted graph can grow rapidly with the row count.
The implementation enumerates by threshold. The manuscript gives the
separate implicit ranked enumeration using Eppstein's path theorem.
