# Breakpoint Center is fixed-parameter tractable in the radius

For any number of input genomes on the same gene set, the cycle-aware algorithm finds a center within breakpoint distance $d$ of every input in $d^{O(d)}\operatorname{poly}(n,k)$ time for positive $d$. It covers Gramm's signed linear model with fixed end markers and the directed and undirected unsigned linear models. Radius zero is handled by comparing the input adjacency sets. [Gramm, §7.5, question 3](https://d-nb.info/973911271/34#page=149) · [Proof](docs/paper.md)

The search branches on insertions and deletions of reference-relative adjacencies. Temporarily cut cycles identify additional safe deletion branches while preserving the radius budget. The pinned build, axiom audit, and default-kernel Comparator passed the six finite-set and search targets. The manuscript proves the concrete genome encoding, graph completion, and runtime.

The [ordered-cut proof](alternatives/ordered-cut-compression/README.md) is a second algorithm for signed orderings. It guesses the distance to the reference and calls a completion test at terminal search states. Its cut relocation argument also appears in the [minimum-distance completion variant](../gramm2003-consensus.19-breakpoint-center-fpt-pr-518/README.md), which uses the completion oracle at every search node and extends it to unsigned singleton blocks.

## Reproduce

```sh
python3 checks/check_signed.py
python3 checks/check_unsigned.py
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/BreakpointCenter/comparator.json
```

The Python replay passed 7,353 signed and 2,601 unsigned comparisons. The shipped Comparator configuration also enables NanoDa.
