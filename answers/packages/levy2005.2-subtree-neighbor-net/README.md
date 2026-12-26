# Subtree-weight Neighbor-Net

A complete table of size-`m` split diversities determines a canonical
weighted circular split system. Every split weight is universally
identifiable when `n ≥ 2m − 1`. Below this threshold, invisible split
mass can be redistributed into equal pendant additions.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Original question and prior work](docs/SOURCES.md)
- [Python reconstruction](checks/subtree_net.py) and [Lean scope](docs/FORMALIZATION.md)
- [Standalone Lean source](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256)

```sh
python -B checks/verify.py
python -B checks/verify_independent.py
python -B checks/package.py
```

The input is a JSON object with `n`, `m`, and `rows`. Each row is a
pair containing a list of taxa numbered from zero and a diversity
value. Values can be integers, decimals or fractions written as strings
such as `"3/7"`. Run `python -B checks/subtree_net.py input.json` for an
exact reconstruction or a rejection. With `--noisy`, the program
reports an approximate nonnegative least-squares fit on the selected
order and its numerical KKT residual.
