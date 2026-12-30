# Linear working memory for exact greedy BME

This draft answers [tapo2026.4](../../../questions/tapo2026.4.json). It replaces the quadratic balanced-average table with one value per current tree edge. The implementation uses read-only access to complete pair distances and returns exactly the greedy choices for the given insertion order and tie rule, along with the standard balanced branch lengths.

For an existing split with sides $A$ and $B$, the next edge choice takes linear work in the current tree size. After that choice, the cache update reads the $|A||B|$ old distances across the split once and uses linear working memory. Read-only distances may live in a file or come from a callback.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit and verification scope](docs/RESEARCH.md)
- [Python implementation](src/linear_bme.py) and [exact checks](checks/verify.py)
- [Pinned standalone Palomar source package](SUBMISSION.md)

Run the checks from this directory with `python -B checks/verify.py`. The implementation uses the standard library. Integer and rational distances are exact. Finite floats are interpreted as their stored binary rationals. To call it, put `src/` on the Python import path and pass `grow_bme(n, distance)` a callable for distances between tip indices from `0` through `n-1`. It returns adjacency lists and edge lengths. By default the lengths can be negative, as in the unconstrained balanced fit. `neg_as_zero=True` applies the scikit-bio output convention. The index order determines taxon insertion. The checks include a read-only callback backed by a seekable binary distance file.

Lean proves the gain, retained-edge load update, branch estimate substitution and path-count telescoping under the stated incidence and depth hypotheses. The manuscript gives the traversal, new-edge load updates and storage analysis.

Chris Tapo and Qiyun Zhu posed the memory question. Yves Pauplin, Richard Desper and Olivier Gascuel developed the underlying objective, taxon addition and branch formulas. The-Anh Vu-Le directed the research.
