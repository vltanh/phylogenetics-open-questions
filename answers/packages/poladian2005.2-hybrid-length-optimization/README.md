# Local likelihood refinement of distance-matrix genotypes

For `poladian2005.2`, the draft adds a local optimizer to Poladian's distance-matrix representation. A branch update adds a multiple of the corresponding split cut to the genotype. An exact interval enforces every neighbor-joining decision, including the tie rule. An accepted update changes just that branch and preserves the residual between the genotype and its decoded tree metric.

Jukes–Cantor likelihood is concave as a function of a single edge fidelity with the other lengths fixed. The implementation optimizes one edge at a time, either directly in the genotype or by recomputing a strictly positive additive genotype. The second mode can change the join history while preserving the unrooted topology. On a synthetic quartet example, the two candidate scores change from −1241.179 versus −664.411 to −508.541 versus −633.131 after fitting, reversing which candidate selection favors.

[Draft paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean map](docs/theorem-map.tsv) · [Pinned Palomar archive](submission/palomar-submission.tar.gz)

## Source and earlier results

Poladian's §§3.1–3.3 specify the matrix genotype, neighbor joining decoder, absolute-value repair and JC69 fitness. Section 5.2 p. 419 and §6 p. 421 propose local branch optimization to address the slow convergence of lengths and the persistence of competitor topologies. The 2004 Poladian–Jermiin example uses explicit topology and branch genes. [Poladian 2005](https://doi.org/10.1145/1068009.1068076) · [Poladian and Jermiin 2004](https://gpbib.cs.ucl.ac.uk/gecco2004/LBP017.pdf)

GAML provides an earlier example of a likelihood ranking sensitive to inherited lengths. GARLI fits branches of a proposed topology locally before selection. Its individual is a tree. The exact matrix update here uses the NJ score half-spaces and their constant shifts on pendant directions. [GAML, pp. 1722–1723 and Table 1](https://doi.org/10.1093/oxfordjournals.molbev.a003994) · [GARLI, Ch. 2 §2.5 and Fig. 2-5](https://www.phylo.org/tools/zwicklDissertation.pdf) · [NJ cones, Results](https://doi.org/10.1186/1748-7188-3-5)

The repository and all-state PR search checked the stable ID and matrix genotype and branch-optimization terms. PR #1072 records GARLI for the Brauer question. PR #1376 measures crossover diversity in Poladian's matrix space. The present draft uses the original matrix genotype to carry optimized lengths. [PR #1072](https://github.com/vltanh/phylogenetics-open-questions/pull/1072) · [PR #1376](https://github.com/vltanh/phylogenetics-open-questions/pull/1376)

## Reproduce

```sh
python3 -B checks/verify.py
python3 -B checks/hybrid.py checks/quartet.json --sweeps 8
python3 -B checks/hybrid.py checks/quartet.json --sweeps 8 --reencode
```

The input supplies a symmetric positive dissimilarity matrix with zero diagonal and one aligned sequence per taxon. Letters are A, C, G, T and a dash for an unknown state. The prototype computes join history, branch lengths and the genotype updates with exact fractions. Likelihood fitting uses scaled floating-point pruning within a positive floor and ceiling. The checker compares 6,309 proposed offsets against complete deterministic decodes and 34 fitted likelihoods against exhaustive internal labels, including both candidates in the quartet fixture. Population-level convergence and global profiling of all lengths remain open.

The Lean project pins `leanprover/lean4:v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Eight proofs are unfinished. Lean and Comparator execution were deferred.

Leon Poladian posed the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the mathematical draft, executable checks and Lean statements.
