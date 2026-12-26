# Recovering normal base-set networks under a single-switch Markov model

The exact block distribution identifies the directed network when
the root and Willson's base set are observed, all arcs use the
same unknown binary mutation fidelity, and adjacent sites change
at most one retained hybrid parent. The class allows any hybrid
indegree. The law also identifies the common positive fidelity
when the network has an arc.
[Question willson2008.4](../../../questions/willson2008.4.json)

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](SOURCE_AUDIT.md) and [verification](VERIFICATION.md)
- [Structural decoder](checks/solve.py) and [Lean scope](lean/palomar/MarkovSwitching/formalization.yaml)
- [Standalone source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

Run the exact checks from the package directory.

    python -B checks/verify.py
    python -B checks/independent.py

The decoder takes the identified state emission correlations and
hidden transition support. Pipe JSON into `python -B checks/solve.py`.
The fields are `root`, the distinguished observed name, `labels`, all
observed names, `emissions`, one list of triples
`[label1, label2, "rational correlation"]` per state, and
`transition_edges`, pairs of zero-based state indices. Correlations
between distinct samples lie strictly between zero and one.
The output gives the directed arcs, observed-name map and squared
fidelity. A singleton has no fidelity value.

The finite-block implication uses the published HMM identification
theorem. The executable performs the structural reconstruction
from its identified parameters.

Stephen J. Willson posed the question. The-Anh Vu-Le directed the work.
OpenAI Codex contributed the mathematics, software, checks and
formalization.
