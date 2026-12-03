# Subtree-weight Neighbor-Net

This draft for `levy2005.2` reconstructs a circular split system from complete size-`m` split-diversity observations. It identifies all weights exactly when `n ≥ 2m−1`, characterizes every ambiguity below that threshold, and gives a sharp weight-error bound conditional on a compatible order.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Original question and prior work](docs/SOURCES.md)
- [Exact and noisy reconstruction](checks/subtree_net.py) and [synthetic checks](checks/verify.py)
- [Draft Lean alignment and unfinished proofs](docs/FORMALIZATION.md)
- [Standalone Palomar source](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256)

Run the checks with `python -B checks/verify.py`. The implementation uses the Python standard library. To fit your own complete table, pass a JSON file to `python -B checks/subtree_net.py` with `n`, `m`, and `rows` of the form `[[taxon, …], value]` with taxa numbered from zero. A rational value can be supplied as a string such as `"3/7"`. Add `--noisy` for a fixed-order fit with a reported KKT residual and convergence flag.

Levy, Yoshida and Pachter posed the question. Bryant, Moulton and Spillner supply the consistency theorem. The-Anh Vu-Le directed the work. OpenAI Codex developed the proof, implementation, checks and draft Lean statements. Lean and Comparator execution were deferred.
