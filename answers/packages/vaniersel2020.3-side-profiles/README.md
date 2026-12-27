# Sharp side-count tests for shortest-distance reconstruction

For finite simple unweighted binary level-two networks, a condition on the sorted port counts of each rank-two blob guarantees reconstruction from shortest distances exactly when it excludes $(1,1,1)$, $(0,1,2)$ and $(0,1,3)$. Competitors range over the ambient level-two class. In particular, two sides with at least two ports each suffice. [Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex)

A six-taxon ambiguity witness has one central rank-two blob. Keeping any one of its attachments and replacing the other branches with leaves produces the pendant form $(1,1,0,0)$. Both indistinguishable networks have distance three within each designated leaf pair and eight across pairs. The example addresses the pendant-shape condition in the 2020 question, whose wording leaves the numerical meaning of “enough” open. [Original question, Section 6](https://doi.org/10.1016/j.aam.2020.102075)

The sufficient direction uses the unpublished macaron-suppression theorem and Huber et al.'s published reduced-network characterization. The sharpness examples specialize the published colour swaps. [Published reduced theorem](https://doi.org/10.1016/j.dam.2021.09.026) · [Macaron-suppression manuscript](https://github.com/vltanh/phylogenetics-open-questions/blob/2b251263fd852bebe337fac1150d232635b4c5f3/answers/packages/huber2022.3-macaron-suppression/paper.tex)

Lean proves the profile-rule implications from explicit graph premises, checks the shortest-distance matrices on literal graphs for each forbidden profile, and distinguishes the six-taxon graphs by vertex order. The manuscript supplies the graph-level derivation of the premises. [Formalization scope](docs/AUDIT.md) · [Comparator](lean/palomar/SideProfiles/comparator.json)

## Reproduction

Run from the package directory.

```sh
python -B checks/witnesses.py
python -B checks/review_witnesses.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The archive has `lakefile.toml` at its project root. Its Palomar metadata sits beside the comparator configuration.
