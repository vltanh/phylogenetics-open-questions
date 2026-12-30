# Exact joint concordance updates with a bounded likelihood tail

This partial answer to `ane2007.4` gives an exact one-step topology update for the finite-base Dirichlet process model. It scores candidates plus currently occupied topologies and uses bounded rejection for the rest. It also quantifies mixing in a tractable fixed-parameter regime and shows why hard pruning based on single-gene results can alter the joint posterior substantially.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior work](docs/SOURCES.md)
- [Sampler](checks/concordance.py), [synthetic quartet likelihoods](checks/quartet.py), and [verification](checks/verify.py)
- [Draft Lean alignment](docs/FORMALIZATION.md)
- [Standalone Palomar archive](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256)

Run `python -B checks/verify.py` on Python 3.10 or newer. The sampler takes the uniform-base topology count, concentration, other loci’s ranks, a likelihood callable, a candidate set, a valid bound for unscored likelihoods, and a source of random integers. It requires positive conditional evidence. The implementation uses exact rational arithmetic. The paper’s algorithm also permits nonuniform bases with a conditional sampler for the complement. The quartet check integrates synthetic site likelihoods under a shared prior parameter. The calculation is a small-instance reference, with exact enumeration as a cross-check.

Cécile Ané, Bret Larget, David A. Baum, Stacey D. Smith and Antonis Rokas posed the question. The-Anh Vu-Le directed the work. OpenAI Codex developed the proof, prototype, synthetic checks and draft Lean statements.
