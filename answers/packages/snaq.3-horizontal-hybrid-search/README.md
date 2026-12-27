# Fixing hybrid lengths at zero during level-one quartet search

[Solís-Lemus and Ané](https://doi.org/10.1371/journal.pgen.1005896) propose fixing the incoming hybrid lengths when the parental populations are sampled and extinction can be ruled out. The [Julia implementation](horizontal.jl) uses the topology moves of SNaQ.jl with a quartet likelihood that fixes both physical incoming lengths at zero at every hybrid. It fits ordinary lengths and independent lineage inheritance probabilities.

A separate chronological condition requires equal ages for each hybrid and both parents, with positive elapsed time on ordinary arcs. In a simple binary level-one network, exclude marked edges and the external components attached to each hybrid and its parents. Every other edge admits such a rooting. The [Python implementation](horizontal.py) screens all edges in linear time. The Julia search checks individual rootings and accepts an optional outgroup.

## Julia example

Use Julia 1.11.7 from the package directory. The [environment](checks/julia/Manifest.toml) pins [SNaQ.jl](https://github.com/JuliaPhylo/SNaQ.jl/tree/b1da05b022567514db691c8cc8c362bea696ce94) and [PhyloNetworks.jl](https://github.com/JuliaPhylo/PhyloNetworks.jl/tree/bf10d8510b685df093917c4628ff78338fc0f8cf).

```sh
julia --startup-file=no --project=checks/julia -e 'using Pkg; Pkg.instantiate()'
julia --startup-file=no --project=checks/julia
```

```julia
using SNaQ, PhyloNetworks, Random
include("horizontal.jl")
using .HorizontalSearch

net = readnewick("(O:1,(A:1,((X:1,Y:1):0.7)#H1:0::0.4):0.6,(B:1,(C:1,#H1:0::0.6):0.5):0.3);")
table = SNaQ.DataFrame(t1=["O","A"], t2=["A","B"], t3=["B","X"], t4=["C","Y"],
                       CF1234=[0.55,0.6], CF1324=[0.25,0.2], CF1423=[0.20,0.2])
data = readtableCF(table)
plan = prepare(net,data; outgroup="O")
fitted = fit!(plan)
@assert all(e -> !e.hybrid || iszero(e.length), fitted.network.edge)
grid = grid_search([net],data,[0.25,0.8],[0.3,0.7])
Random.seed!(2)
search = horizontal_search(net,data; moves=(:CHdir,:MVorigin,:nni), hmax=1)
println(writenewick(search.best.network))
```

Use `readnewick` on the physical input. SNaQ's `readnewicklevel1` can transfer length between branches on small cycles. The move generator works on a separate copy. `prepare` returns `nothing` if no compatible root exists. It expects a simple binary level-one topology and distinct taxa in each quartet, one lineage per sampled species. The fitter defaults to ordinary lengths in `[1e-5,10]` and inheritance probabilities in `[0,1]`. `chronological=false` skips the age constraint. `prepare(...; restricted=false)` supplies an unrestricted control for fixed-topology comparisons.

The finite-grid guarantee uses the first-coalescence probabilities and the maximum number of ordinary length coordinates across the input list. It concerns exact scores. The optimizer and proposal loop use floating-point arithmetic and can stop away from the global minimum. The [synthetic checks](checks/pinned_snaq.jl) illustrate that the constrained fit can be cheaper while fitting the data less closely. Thorough sampling alone does not establish the zero restriction, as [Degnan's population-merging example](https://doi.org/10.1093/sysbio/syy040) illustrates.

## Python example

```python
from horizontal import Cactus, horizontal_roots, restricted_grid

triangle = Cactus(6, ((1,0),(2,0),(1,2),(0,3),(1,4),(2,5)), frozenset({0,1}))
assert horizontal_roots(triangle) == (2,)
for network, root, lengths, gamma in restricted_grid([triangle],[0.1,0.2],[0.3,0.7]):
    assert root == 2 and lengths[:2] == (0.0,0.0)
```

## Paper and checks

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Lean library](LEAN.md) · [Reproduction](VERIFICATION.md)

Claudia Solís-Lemus and Cécile Ané proposed the constraint. The-Anh Vu-Le directed the investigation. OpenAI Codex assisted with the proofs, formalization, paper and implementation.
