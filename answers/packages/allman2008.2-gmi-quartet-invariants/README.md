# The general Markov plus invariable-sites ideal on a resolved quartet

For each resolved quartet and arbitrary state count, the manuscript gives the full ideal by saturating explicit rank and cherry commutation equations in the nonconstant coordinates. An example shows why the split minors alone fail for every state count above two. [Catalogue question allman2008.2](../../../questions/allman2008.2.json)

- [Manuscript](docs/paper.pdf), [TeX source](docs/paper.tex) and [primary sources](docs/SOURCES.md)
- [Exact replay](checks/verify.py) and [independent algebra checks](checks/oracle.py)
- [Lean scope](docs/FORMAL_SCOPE.md) and [standalone archive](submission/palomar-source.zip)

Run the witness and archive checks with Python 3. The independent Gröbner-basis and tensor checks use SymPy 1.14.0.

    python checks/verify.py
    python checks/oracle.py
    python checks/package.py --check
