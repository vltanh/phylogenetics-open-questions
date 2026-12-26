# Robust reconstruction of critical Potts broadcasts on regular trees

This package addresses [janson2004.1](../../../questions/janson2004.1.json). At $B\lambda^2=1$, the symmetric Potts broadcast is robust for every admissible channel with at least five states. In four states it is robust precisely at the antiferromagnetic degrees $9\le B\le24$. These outcomes cover Janson and Mossel’s power, reset and marked-erasure boundaries. The question for arbitrary ergodic channels remains open.

- The research draft is in [TeX](docs/paper.tex) and [PDF](docs/paper.pdf). The proof uses a quadratic posterior expansion and a cubic correction in four states.
- [verify.py](checks/verify.py) checks the four-state expansion coefficients by finite exact formal power series and checks the degree boundary. It runs with the Python standard library. The manuscript gives the general analytic proof.
- [Theorem map](docs/theorem-map.tsv) links the manuscript to the five Lean targets. The proof of each target is unfinished. All five library and five Challenge placeholders are intentional. The standalone [Palomar source archive](palomar-source.zip) includes the pinned Lean project, manuscript, checks and manifest. Lean and Comparator compilation are deferred.
- [check_statements.py](checks/check_statements.py) checks the draft signature, independent Challenge definition and Comparator copies. [package.py](checks/package.py) regenerates and verifies the archive.

Svante Janson and Elchanan Mossel posed the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the proof, exact checks and draft Lean statements. A separate Codex agent independently checked the mathematical argument.
