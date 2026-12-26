# Alignment detours certify pair-HMM inference functions

For the independently parameterized pair HMM in Eq. (4), a supplied alignment map has a common strict cost on its distinct summaries exactly when its local detours have no balanced positive integer combination. Retaining two distinct summaries per state gives a separation oracle. Marking lexicographically earlier detours handles fixed tie-breaking at boundary parameters. [Catalogue question pachter2004-parametric.1](../../../questions/pachter2004-parametric.1.json)

- [Manuscript](docs/paper.pdf), [source references](RESEARCH.md) and [Lean scope](docs/FORMAL_SCOPE.md)
- [Exact replay](checks/verify.py), [independent oracle](checks/oracle.py) and [standalone archive](submission/palomar-source.tar.gz)

Run the deterministic checks with Python 3. The independent LP oracle uses SciPy 1.18.1 and checks its certificates over rationals.

    python checks/verify.py
    python checks/oracle.py
    python checks/package.py --check
