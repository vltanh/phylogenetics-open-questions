# Exact integration of shared reticulation probabilities

This draft addresses `jin2006.3` for the all-tree likelihood at fixed network and substitution parameters. Fresh independent probabilities have exactly the same effect as their means. For probabilities shared across sites, the draft characterizes which moments change the likelihood, gives an exact width-sensitive algorithm, and proves sharp joint support bounds when the switching emissions have full column rank.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior work](docs/SOURCES.md)
- [Python implementation](checks/integrate.py) and [exact synthetic checks](checks/verify.py)
- [Draft Lean alignment](docs/FORMALIZATION.md)
- [Pinned standalone Palomar archive](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256)

Run `python -B checks/verify.py` with Python 3.10 or newer. The reference integration routine takes one `Factor` per observed site. Its table maps tuples of binary switches in scope order to conditional likelihoods. Each probability variable has a quadrature rule mapping nodes to weights, and the caller supplies an elimination order. Passing fractions permits exact evaluation when these inputs are rational. A direct beta-moment expansion serves as an independent check.

Guohua Jin, Luay Nakhleh, Sagi Snir and Tamir Tuller posed the question. The-Anh Vu-Le directed the work. OpenAI Codex developed the proof, implementation, synthetic checks and draft Lean statements.
