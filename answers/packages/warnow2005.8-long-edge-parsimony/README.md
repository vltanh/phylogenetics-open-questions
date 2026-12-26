# Hard instances and an exact tractable class for long-distance genome parsimony

This partial answer to [warnow2005.8](../../../questions/warnow2005.8.json) concerns signed circular orders on a common set of distinct markers. Breakpoint phylogeny remains NP-hard when each pair shares at most $M^\epsilon$ of its $M$ adjacencies. For breakpoint and inversion phylogeny, there are hard instances in which every optimum has long pendant edges and long distances on any prescribed fraction below one of the internal edges.

For guarded orientation data, an exact algorithm constructs an optimum topology and ancestral orders. The exponential factor depends on the largest component of the incompatibility graph of distinct input splits. The same algorithm applies to breakpoint data with a modular pad. The padding theorem permits odd composite moduli with distinct unit steps and gives the exact cost increment on every topology. An efficient general method for arbitrary long-edge orders remains open.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source comparison](RESEARCH.md) and [proof correspondence](docs/FORMALIZATION.md)
- [Finite checks](checks/verify.py)
- [Lean library](lean/LongEdgeParsimony/Main.lean), [Challenge](lean/palomar/LongEdgeParsimony/Challenge.lean), [Solution](lean/palomar/LongEdgeParsimony/Solution.lean), [Comparator](lean/palomar/LongEdgeParsimony/comparator.json) and [standalone archive](submission.zip)

Run the package checks and proof audit from this directory.

```sh
python3 -B checks/package.py
python3 -B checks/verify.py
(cd lean && lake build && lake env lean -DwarningAsError=true scripts/Audit.lean)
python3 -B checks/comparator.py
```

Only the Challenge contains benchmark placeholders. The library and Solution pass the axiom audit. Local Comparator replay used Lean, NanoDa and verified Con-Ron. The complexity reductions and reconstruction algorithm are manuscript arguments.

Tandy Warnow posed the question. The-Anh Vu-Le directed this contribution.
