# Counting hybrid vertices under a level bound

This draft addresses `habib2012.1`. Habib and To asked whether minimizing the total number of hybrids in a witness to dense rooted triplets is fixed-parameter tractable in the maximum number per network block. Their theorem gives polynomial time at each fixed level with an exponent depending on the cap.

A tree-compatible SN-set with a dominating representative can be compressed without changing the optimum at any cap. A finite search after repeated compression is fixed-parameter tractable in the size of the unique residual profile. Reticulating SN-sets can share hybrids: two fully ambiguous three-taxon modules require four hybrids at cap two and only three at cap three. The draft gives a general module-count lower bound and an exact cap-three family with arbitrarily many modules. The level-only FPT question remains open.

- [Paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](SOURCE_AUDIT.md)
- [Draft Lean statements](lean/HybridBudget/Main.lean) and [Palomar metadata](lean/palomar/HybridBudget/formalization.yaml)
- [Standalone Palomar archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Run `python3 -B checks/verify.py` to check displayed triplets, level caps, hybrid counts, and the reduction on synthetic small profiles. The verifier uses only the Python standard library. It checks the explicit module witnesses and the preprocessing. The bounded-core enumeration and its runtime analysis are specified in the manuscript. The ten draft Lean proof targets have explicit `sorry` placeholders. Lean and Comparator compilation are deferred.

Michel Habib and Thu-Hien To posed the question and developed the dense SN-set algorithm. The-Anh Vu-Le directed the research. OpenAI Codex contributed the proof drafts, code, checks and Lean statements.
