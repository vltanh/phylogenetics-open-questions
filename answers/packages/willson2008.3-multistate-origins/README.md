# Multistate reconstruction on normal networks by mutation events

Read each observed state as an injective code by elementary events. A rooted hierarchy allows successive changes of one character, such as A to B to C on a normal path. The origin and immediate-retention rules then let Willson's known- and unknown-network procedures recover multistate genomes. The draft also tests data compatibility on a known graph and gives a counterexample when literal state origins are unique without a hierarchy. [Willson (2008), §5, p. 348 and Theorems 3.1 and 4.1](https://doi.org/10.1016/j.jtbi.2008.02.015)

- [Paper](docs/paper.pdf) and [LaTeX](docs/paper.tex).
- [Reference known-network reconstruction](code/reconstruct.py) and [synthetic verification](checks/verify.py). Run **python -B checks/verify.py** from the package root with Python 3.10 or newer. Unknown-network reconstruction uses Willson's published procedure.
- [Draft Lean](lean/) covers six matching statements, with three unfinished Solution proofs. Lean and Comparator were deferred.
- [Standalone Palomar archive](submission.zip) and [SHA-256 checksum](SHA256SUMS).

The-Anh Vu-Le directed the research. OpenAI Codex assisted with mathematical reasoning, source review, code, writing and Lean drafts. The manuscript credits Willson for the reconstruction theorems and prior work for state-tree codes and binary reductions.
