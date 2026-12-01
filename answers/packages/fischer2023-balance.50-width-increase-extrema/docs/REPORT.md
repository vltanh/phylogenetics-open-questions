# Question and proof audit

Fischer, Herbst, Kersting, Kühn and Wicke, *Tree Balance Indices* (2023), Section 23.6, pp. 306–309, ask for a recursive representation of the largest signed increase in all-vertex level widths, the binary maximum and all its maximizers for general leaf counts, and the number of minimizers among arbitrary phylogenetic shapes. Section 4.2, p. 42, defines a recursive tree shape statistic by a fixed-length real vector and symmetric child updates. Theorem 23.13 resolves binary powers of two. Theorem 23.14 and Corollary 23.2 give the minimum and the binary equality case. The first coordinate of the present two-coordinate update is the requested statistic. The second is an unbounded integer storing the profile. We give no bounded-word or scalar recursion.

The binary lower bound counts ancestors of the forks needed in each of the two levels before a maximal gain. Consecutive left-packed forks realize all ancestor ceilings simultaneously. Adding forks below the established gain realizes each larger leaf count. The characterization permits arbitrary occupied prefixes and remainders at all of the grandchildren. The count of minimizers quotients level-wise parent maps by independent permutations of each level. A root can have arbitrary degree in the general tree class. The minimum-one condition implies binary degree at the root alone.

The repository and all-state PR search found the companion papers [width](https://github.com/vltanh/phylogenetics-open-questions/pull/607) and [stochastic width increase](https://github.com/vltanh/phylogenetics-open-questions/pull/611). They concern finite laws on random binary trees. The absolute-difference index in the survey, Section 24.5, uses different extrema. Searches for the signed formulation, tree profiles, and extrema included the [survey](https://doi.org/10.1007/978-3-031-39800-1_23) and Bauman and Rosenberg, [Appendix A.26](https://arxiv.org/abs/2610.40894), which discusses representability in their statistical bases.

## Checks

- Exact enumeration of all rooted nonunary unordered shapes through 10 leaves independently reproduces the Burnside counts and the profile recursion.
- Exact enumeration of all rooted binary unordered shapes through 16 leaves independently reproduces the binary optimum. A second check enumerates attainable binary profiles by grafting all splits through 22 leaves.
- The TeX manuscript was rendered to PDF with Tectonic. Registry schema and static source checks cover the standalone layout and the ten named comparator targets.
- Lean elaboration, compilation, comparator execution, and axiom audits were deferred. Nine implementation proofs use explicit `sorry`. The derived recursion has a short proof script. Challenge contains ten intentional placeholders. The manuscript proves the combinatorial bijection from finite rooted shapes to orbits of level maps, which the cardinality statements represent directly. The prefix theorem represents free grafts by their unrestricted levels below the displayed fork counts.

## Contributions

The finite bound for every leaf count, complete prefix characterization, cycle sum and profile-code recursion are the claims of this manuscript. The published power-of-two case, minimum value and binary minimizer are prior results. The cycle sum is finite and exact. Its running time is not polynomially bounded here.
