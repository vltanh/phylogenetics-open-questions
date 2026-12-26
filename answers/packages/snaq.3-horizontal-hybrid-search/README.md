# Fixing hybrid lengths at zero during level-one quartet search

Solís-Lemus and Ané proposed setting both incoming hybrid branch lengths to zero in future SNaQ implementations. This draft specifies a physical parameterization that fixes the two actual coalescent lengths on every scored candidate. For simple binary level-one networks it also detects when the two parents can be contemporaneous with the hybrid while ordinary arcs have strictly positive chronological duration. The optional chronological screen finds all possible root edges in linear time. A bounded finite-grid result controls score approximation on a supplied list of topologies.

Read the [paper](docs/paper.pdf) or [TeX source](docs/paper.tex). The original question is in the Branch lengths discussion on pp. 16–17. [Solís-Lemus and Ané (2016)](https://doi.org/10.1371/journal.pgen.1005896)

The screen combines a temporal-cactus condition with an Euler-interval algorithm for screening every root edge. Stock SNaQ allows zero on identifiable hybrid arcs and can optimize away from it. The average-distance zip-up of Xu and Ané preserves average tip distances. Allman et al. show that quartet CFs can identify both lengths on longer cycles with at least two descendant taxa. PhyNEST uses a separate sequence likelihood with one zero hybrid arc by construction, and both incoming arcs have zero length there only if the parent ages coincide. [Huber et al., Lemma 1](https://doi.org/10.1007/s00026-023-00656-0), [Holtgrefe et al., Theorem 4](https://doi.org/10.1007/s12064-025-00453-8), [Xu and Ané, Proposition 3](https://doi.org/10.1007/s00285-022-01847-8), [Allman et al., Proposition 24](https://doi.org/10.1007/s11538-024-01339-4), [Kong, Swofford and Kubatko, Numerical optimization of branch lengths and inheritance probabilities](https://doi.org/10.1093/sysbio/syae054)

## Checks

Run the Python standard-library check from this package directory with `python3 checks/verify.py`. The test constructs each possible rooting independently using unmarked forest components and checks the equality quotient for cycles. It compares 37,440 root placements on 755 graphs and checks 160 restricted model candidates. `horizontal.py` contains the screen and the grid candidate generator for a root-invariant score.

Run the SNaQ check with Julia 1.11.7.

```sh
julia --startup-file=no --project=checks/julia -e 'using Pkg; Pkg.instantiate(); include("checks/pinned_snaq.jl")'
```

The six-taxon test observes that the stock fixed-topology optimizer frees zero inputs. A second check supplies both zeros at each of 27 fixed-parameter score calls. The versions are pinned at [SNaQ 1.2.1](https://github.com/JuliaPhylo/SNaQ.jl/tree/b1da05b022567514db691c8cc8c362bea696ce94) and [PhyloNetworks 1.5.0](https://github.com/JuliaPhylo/PhyloNetworks.jl/tree/bf10d8510b685df093917c4628ff78338fc0f8cf).

The construction covers simple binary level-one topologies with free branch-specific population scales when chronological compatibility is required. A native proposal-loop integration, practical speed comparison and assessment of the assumption on real data remain open. See [LEAN.md](LEAN.md) for the standalone uncompiled Lean package.

Claudia Solís-Lemus and Cécile Ané posed the question. The-Anh Vu-Le directed the research. OpenAI Codex drafted the algorithm, proofs, reference checks and Lean targets. A separate Codex agent reviewed the manuscript proofs.
