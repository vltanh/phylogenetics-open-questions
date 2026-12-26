# Identifiability of finite Markov chains with Markov regime

For \(r\) regimes, alphabet size \(d\) and fixed memory \(m\), positive models are generically identifiable, up to one common regime permutation, from \(m+2k+1\) initial observations if \(\binom{k+d-1}{d-1}\ge r\). The recovered parameters are the hidden transition, observation kernels and initial joint law. [Original question](../../../questions/allman2009-identifiability.2.json)

- [Manuscript](docs/paper.pdf), [TeX](docs/paper.tex) and [source scope](docs/SOURCES.md)
- [Population recovery](checks/recover.py), [exact checks](checks/verify.py) and [literal hidden-path oracle](checks/oracle.py)
- [Lean scope](docs/FORMAL_SCOPE.md) and [standalone archive](submission/palomar-source.tar.gz)

The reconstruction accepts a complete rational probability table for the required observation window. It uses exact observable minors and tries rectangle choices until their cross ratios separate the regimes at each context. Install the dependencies from [checks/requirements.txt](checks/requirements.txt) to run the checks.

~~~sh
python -B checks/verify.py
python -B checks/oracle.py
python -B checks/package.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
~~~
