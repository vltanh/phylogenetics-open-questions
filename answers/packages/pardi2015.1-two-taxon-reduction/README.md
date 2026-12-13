# Two-taxon reduction for the NELP conjecture

Any mixed NELP and non-NELP pair of funnel-free networks with equal rooted weighted display sets has a two-taxon counterpart with positive integer lengths. A rectangular two-taxon display set determines a unique funnel-free realization with tree topology. These results settle the conjecture when either network has rooted-tree topology, including arbitrary finite length sets. [Original question](https://doi.org/10.1371/journal.pcbi.1004135)

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Executable exact checks](checks/verify.py)
- [Prior work and scope](docs/SOURCES.md)
- [Lean draft scope](docs/FORMAL_SCOPE.md) and [standalone Palomar source](submission/palomar-source.tar.gz)
- [Credits](docs/CREDITS.md)

Run the exact finite checks with Python 3.10 or later.

~~~sh
python -B checks/verify.py
python -B checks/package.py --check
~~~

The C++17 checker in checks/search.cpp repeats the bounded two-taxon comparison with length sets contained in {1,2}. The complete run used the arguments 6 and 10 for the vertex and arc limits. The default searches up to five vertices.

Seven Lean proofs are unfinished. Compilation and Comparator were deferred.
