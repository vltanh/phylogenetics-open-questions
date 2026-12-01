# Sharing shortest paths in optimal metric realizations

**Partial for bordewich2020.16.** For any totally split-decomposable finite metric, each group of potentially interacting routes can be optimized independently. The tight-span one-skeleton contains an optimal realization when each group has at most two demands or all its demands share a terminal. The test uses the distance matrix and permits arbitrarily large dimension. Components with several sources and more than two interacting distances remain open in general. [Original question, §3.6](https://doi.org/10.4230/DagRep.9.10.134)

The [paper](docs/paper.pdf) and [TeX](docs/paper.tex) give the decomposition, an exact parameterized algorithm for unrestricted length, the treatment of octahedral blocks, and a subset recurrence for a single source. The [report](docs/REPORT.md) records proof status and executed checks. The [Lean project](lean/GeodesicSharing) and [standalone Palomar specification](lean/palomar/GeodesicSharing) accompany the manuscript.

Run `python3 -B checks/verify.py` to compare the two-demand formula and the subset algorithm with direct unions of geodesics on small graphs.
