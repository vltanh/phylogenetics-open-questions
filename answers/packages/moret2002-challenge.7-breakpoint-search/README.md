# Exact breakpoint phylogeny at fixed MST excess

A partial answer to `moret2002-challenge.7` for signed circular genomes with
the same set of unique markers. The exact search uses only ancestral
orders near an observation and a Steiner search over groups of observed
states. It bypasses enumeration of binary tree topologies. The method
runs in polynomial time for fixed MST excess. The reference solver
recovers optima for constructed datasets of 20 and 64 distinct genomes
whose observed-genome minimum spanning trees are suboptimal.

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and prior-work audit](RESEARCH.md)
- [Reference solver](checks/search.py) and [independent checks](checks/verify.py)
- [Draft Lean statements](lean/BreakpointSearch/Main.lean)
- [Standalone pinned Palomar source archive](submission.zip)

Run the checks from this directory with `python -B checks/verify.py`.
The solver accepts nonempty signed marker lists with the same distinct
absolute marker names and returns a state-labelled metric Steiner tree.
The paper describes converting that result into a binary phylogeny.

Seven Lean proofs remain unfinished. Lean and Comparator compilation
were deferred. The asymptotic search, all-topology conversion and full
sharpness family appear in the manuscript. Practical performance on
arbitrary twenty-genome inputs remains open in this package.

Bernard M. E. Moret and Tandy Warnow posed the problem. OpenAI Codex derived
and drafted the result under The-Anh Vu-Le's direction.
