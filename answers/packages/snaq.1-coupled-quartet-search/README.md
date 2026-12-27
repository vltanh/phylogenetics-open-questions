# Shared quartet evaluation and distinguishable candidate search beyond level one

The draft extends the computational part of the original SNaQ quartet pseudolikelihood to rooted networks with intersecting reticulation cycles. It shares a memo table over the four labelled lineage locations for every quartet query on a given network. For v vertices and at most two parents per vertex, the full table costs O(v⁴) arithmetic plus output work. Both independent and common inheritance are supported. For binary networks with distinct sampled species, setting each survival parameter to zero also gives the weighted displayed-tree quartet law. [SNaQ, Equation (1) and Discussion, p. 16](https://doi.org/10.1371/journal.pgen.1005896), [Ané et al., Algorithm 1](https://doi.org/10.1007/s00285-024-02050-7)

For supplied compact semialgebraic metric domains, the coupled CF image determines the optimized score for every data table. The converse holds as well. The paper specifies an exact continuous search through real quantifier elimination and preserves candidate ambiguity when images overlap. The executable scorer handles finite rational candidate grids. It does not implement continuous elimination, identify an unrestricted graph class, or claim measured topology-search speed.

Read the [paper](docs/paper.pdf) or [TeX source](docs/paper.tex). Run the exact checks with `python3 checks/verify.py`. They exercise a six-taxon level-two network, both inheritance models, alternate vertex and edge orders, repeated sample slots, independent displayed-tree switch enumeration, and exact ties and winners.

The Julia check compares all 15 quartet vectors for each of two inheritance models against pinned QuartetNetworkGoodnessFit on the same network.

```sh
julia --startup-file=no --project=checks/julia -e 'using Pkg; Pkg.instantiate(); include("checks/pinned_qgof.jl")'
```

See [LEAN.md](LEAN.md) for the pinned standalone Palomar and uncompiled Lean sources.

Claudia Solís-Lemus and Cécile Ané posed the question. The-Anh Vu-Le directed the research. OpenAI Codex drafted the method, proofs, exact checks and Lean targets. A separate Codex agent reviewed the manuscript proofs.
