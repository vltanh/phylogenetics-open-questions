# Prescribed-root tree-child orientation of cuttable networks

A tree-child orientation can be constructed in linear time at any prescribed edge of an unrooted binary 4-cuttable network. On unrestricted inputs, the prescribed-edge problem is NP-complete by the source reduction with its designated pendant edge.

The manuscript gives a many-one hardness reduction for Unrooted Tree-Basedness on two-leaf networks. It also proves NP-completeness of partial-leaf Unrooted Tree Containment on q-cuttable inputs for every fixed positive q. The partial-leaf variant allows a query tree on a subset of the network's leaf set.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Primary sources and verification scope](docs/RESEARCH.md)
- [Python construction](src/cuttable_root.py) and [synthetic checks](checks/verify.py)

Run `python -B checks/verify.py` from the package directory. The draft consists of the manuscript and executable checks.

The-Anh Vu-Le directed the research, with help from OpenAI Codex.
