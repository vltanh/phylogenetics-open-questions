# Exact DCJ parsimony with shared adjacencies and ancestral separators

This package advances [moret2005-content.13](../../../questions/moret2005-content.13.json). Shared observed adjacencies and telomeres can be removed without changing the optimum with unrestricted double-cut-and-join operations. For fixed, single-copy markers on linear and circular chromosomes, an optimum of at most \(K\) operations reduces to at most \(4K\) active extremities and \(K+1\) distinct observed genomes. A Steiner solve then finds an exact optimum on all topologies.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](checks/source-audit.md) and [exact checker](checks/verify.py)
- [Lean draft](lean/DCJSeparators/Main.lean) and [proof inventory](LEAN.md)
- [Standalone pinned Palomar source](submission.zip) and [SHA-256](submission.zip.sha256)

The relationship is Partial. The package gives exact composition on a compatible decomposition. Choosing a practical cover and interface states for arbitrary divergent data, and handling duplications or gene-content changes, remain open. OpenAI Codex derived and drafted the results under The-Anh Vu-Le's direction. Moret, Tang and Warnow posed the question.
