# Worst-case initialization of FastTree's top-hit lists

Distinct, gap-free nucleotide alignments can force FastTree 1.0 to compare every leaf with every leaf, giving \(\Theta(N^2L)\) distance work in the initializer. The greedy coverage count controls when faster initialization occurs. A separate family gives an accepted transfer whose list misses every actual top hit of the recipient. [Original question](../../../questions/fasttree.1.json)

- [Manuscript](docs/paper.pdf), [TeX](docs/paper.tex) and [release sources](docs/SOURCES.md)
- [Exact checks](checks/verify.py), [direct Hamming oracle](checks/oracle.py) and [historical native diagnostic](checks/native_v1.py)
- [Lean scope](docs/FORMAL_SCOPE.md) and [standalone archive](submission/palomar-source.tar.gz)

~~~sh
python -B checks/verify.py
python -B checks/oracle.py
python -B checks/package.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
~~~
