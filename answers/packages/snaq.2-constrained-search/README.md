# Joint split constraints in level-one quartet searches

[Paper](docs/paper.pdf) · [Proof map](docs/FORMALIZATION.md) · [Julia implementation](constraints.jl)

Test a species topology before fitting quartet concordance factors. A single displayed tree must meet all `:require` and `:forbid` rules. A rule on a subset ignores the remaining taxa. Each side must have at least two distinct names and the sides must be disjoint.

Run from the package directory with Julia 1.11.7.

```sh
julia --startup-file=no --project=checks/julia -e 'using Pkg; Pkg.instantiate()'
julia --startup-file=no --project=checks/julia checks/verify.jl
julia --startup-file=no --project=checks/julia
```

```julia
using PhyloNetworks, SNaQ, Random
include("$(pwd())/constraints.jl")
using .ConstrainedSearch
n=readnewick("(O:1,(A:1,((X:1,Y:1):0.7)#H1:0.4::0.4):0.6,(B:1,(C:1,#H1:0.6::0.6):0.5):0.3);")
a=SplitRule(["A","X"],["O","B"])
b=SplitRule(["C","X"],["O","A"])
@assert screen(n,[a]).ok && screen(n,[b]).ok
@assert !screen(n,[a,b]).ok
@assert screen(n,[a,SplitRule(b.left,b.right,:forbid)]).ok
```

The split `AX|OB` and the split `CX|OA` need opposite parents. The fields `conflict` and `witness` give rule indices or a chosen incoming edge per hybrid. The field `count` counts switchings, including choices inducing the same tree. The field `mass` uses independent inheritance and floating point arithmetic. It is `missing` if a forced choice lacks a valid probability pair. A zero probability does not make an edge unavailable.

Use `:some`, `:all` or `:none` to test an individual split over the whole set of switchings. These rules place no restriction on the common witness once the test passes.

Use `fit_candidates(networks,data,rules)` for a fixed stream or `search_moves(start,data,rules; hmax=1)` for local proposals from a feasible topology. The species in the quartet data must agree with the network. The pinned Julia environment fixes the versions of the internal SNaQ interfaces. See [the experiment](checks/verify.jl) for data construction, fitting order, a move schedule and repeated alleles.

## Verification

```sh
(cd lean && lake build)
python3 checks/sync_palomar.py --check
python3 checks/check_routes.py
python3 checks/comparator.py
python3 checks/build_archive.py --check
```

The Lean toolchain and dependency revisions are in [lean](lean). Comparator requires its external executable and kernels. The archive contains the sources and paper. The rules describe unrooted partial splits on named species. They may overlap. The algorithm also tests individual display in some, every or no switching. The comparison of minima assumes the same candidate list and scores. The local search is heuristic. The implementation supports the SNaQ repeated-allele workflow and does not fit arbitrary unresolved individual stars.
