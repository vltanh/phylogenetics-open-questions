# Exact consensus of unrooted parent trees

**Claimed** for `steel2000-supertrees.2`. The algorithm computes the strict and majority consensus over every parent topology, including multifurcating parents. It counts how many parents contain each split and returns the star on incompatible input. A separate mode restricts the population to binary parents. The two definitions can give different majority trees. [Draft paper](docs/paper.pdf) · [TeX](docs/paper.tex)

Run `python3 checks/consensus.py` with a JSON array of unrooted source trees on standard input. A leaf is a string. A nested list groups branches and the outermost list gives the neighbors of an internal vertex. For example, the input below has two parents and six nontrivial splits, each supported once. Both consensus trees are stars. Output split sides omit the lexicographically first taxon. Pass `--binary` to count only binary parents.

```json
[["1","2",["4","5"]], ["3","4",["1","6"]], ["5","6",["2","3"]]]
```

The general search is polynomial for bounded fractional cover of the resolved source scopes and can grow exponentially on unrestricted profiles. For two caterpillars sharing their endpoints, `python3 checks/spines.py 300 300` computes both consensus split lists on 602 taxa by a quadratic-size integer recurrence. The function `spine_counts` exposes every support count. [General implementation](checks/consensus.py) · [Two-caterpillar implementation](checks/spines.py)

Run `python3 -B checks/verify.py` for 1,462 direct comparisons against exhaustive topology enumeration in both modes, plus comparisons of both algorithms over 36 pairs of caterpillar sizes, the original six-label example, a marker-reduction check and a majority discrepancy. Literature and the scope of the hardness results are discussed in the paper. The earlier selection notes in [PR #169](https://github.com/vltanh/phylogenetics-open-questions/pull/169) already identified binary terrace counting and SIESTA as relevant prior work. Prior work includes rooted strict consensus, binary terrace counting and support calculations on preselected bipartitions. [Steel 1992](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/complexity.pdf) · [Dobrin et al. 2018](https://doi.org/10.1186/s12862-018-1162-9) · [Vachaspati and Warnow 2018](https://doi.org/10.1186/s12864-018-4621-1)

The [Palomar package](lean/palomar/ParentCounts/formalization.yaml) has 17 uncompiled Lean targets and 12 explicit proof holes. The static checks cover metadata, source layout, synchronized definitions and target names. The Lean targets use finite split hierarchies, encode the complexity arguments through enumeration bounds and polynomial-size reductions, and leave published hardness theorems as cited inputs to the manuscript.
