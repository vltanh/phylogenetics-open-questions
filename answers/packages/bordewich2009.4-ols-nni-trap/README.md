# An exact additive local minimum for OLS minimum evolution

The 454-taxon example for bordewich2009.4 is a strictly positive tree metric. A wrong binary tree with just three incorrect splits scores better than every NNI neighbor under signed OLS minimum evolution. One unrestricted SPR improves it. The draft extends the failure to any fixed bound on the number of leaves in a detached subtree and gives a recovery theorem when each unresolved region of the initial consensus has four incident branches. [Original question](https://doi.org/10.1109/TCBB.2008.37)

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact Python checks](checks/verify.py)
- [Primary sources and PR comparison](docs/SOURCES.md)
- [Lean draft scope](docs/FORMAL_SCOPE.md) and [standalone Palomar source](submission/palomar-source.tar.gz)
- [Credits](docs/CREDITS.md)

Run the checks from this directory with Python 3.10 or later.

~~~sh
python -B checks/verify.py
python -B checks/package.py --check
~~~

Seven Lean proof placeholders remain. Compilation and Comparator were deferred.
