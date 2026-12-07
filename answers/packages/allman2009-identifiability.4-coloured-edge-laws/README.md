# Finite edge-colour block model identification

The manuscript answers `allman2009-identifiability.4` by transferring binary conditional row rank to arbitrary finite colour alphabets. It gives generic identification of a fixed number of groups from the exact coloured graph law on `2d + 2` vertices when degree-`d` colour monomials have sufficient dimension. The joint star tables recover one group labelling with tied priors and with overlapping coordinates in the group signatures.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact reconstruction](checks/recover.py), [reference checks](checks/verify.py), and [independent complete-law checks](checks/verify_independent.py) with [pinned Python dependency](checks/requirements.txt)
- [Lean proof](lean/ColouredEdges/Results.lean), [Comparator manifest](lean/palomar/ColouredEdges/comparator.json), and [standalone archive checksum](submission/SHA256SUMS)

Lean proves conditional rank transfer, the rank lower bound on the number of groups from the star Gram table, and identification from the finite star tables. It constructs a positive symmetric edge model realizing prescribed nearby profiles and proves full star rank at depth `r - 1` for injective profiles. The graph-law derivation of the star tables, the generic binomial depth bound and the application of the published Kruskal theorem are manuscript arguments.

Elizabeth S. Allman, Catherine Matias and John A. Rhodes posed the question. The-Anh Vu-Le directed the research.
