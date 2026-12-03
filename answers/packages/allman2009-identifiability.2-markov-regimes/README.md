# Identifiability of finite Markov chains with Markov regime

Draft resolution of [allman2009-identifiability.2](../../../questions/allman2009-identifiability.2.json) for the finite model cited in the original question. For (r) hidden regimes, alphabet size (d) and fixed observation memory (m), generic positive models are identifiable from (m+2k+1) initial observations whenever (inom{k+d-1}{d-1}ge r). The recovered parameters include the initial law and share a single regime permutation.

[Draft paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source audit](docs/SOURCES.md) · [Lean scope](docs/FORMAL_SCOPE.md) · [Palomar archive](submission/palomar-source.tar.gz)

For the exact reconstruction checks, install the pinned Python dependencies in `checks/requirements.txt` and run `python checks/verify.py`. Run `python checks/package.py --check` to check the source archive. Nine Lean proofs remain unfinished, and compilation was deferred.
