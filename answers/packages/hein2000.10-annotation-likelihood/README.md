# Integrating categorical annotations into a statistical homology test

The draft answers [hein2000.10](../../../questions/hein2000.10.json) with a likelihood model for separately observed categorical reports. Conditional on a common divergence, the pair of reports has a reversible transition model. The independent-equilibrium hypothesis gives product stationary marginals. The annotation correction is an expectation under the sequence-only divergence posterior. A report missing by design cancels, and the expected log correction under common ancestry is conditional mutual information.

- [Manuscript](docs/paper.pdf), [TeX](docs/paper.tex), and [source scope](docs/SOURCES.md).
- `python checks/verify.py` checks product categorical chains and noisy reports with exact rational arithmetic.
- `python checks/independent.py` checks a synthetic three-state model by explicit matrix powers and independent spectral projections.
- [Lean scope](docs/FORMALIZATION.md) and [standalone source archive](submission/source.tar.gz).
