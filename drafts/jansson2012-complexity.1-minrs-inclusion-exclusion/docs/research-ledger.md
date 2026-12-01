# Selection and literature ledger

## Selected question

`jansson2012-complexity.1`, theoretical combinatorics, asks for an exact
`O*(2^n)` algorithm for MinRS. It dates to the 2012 SIAM paper (preliminary
version 2010), has a concrete algorithmic objective, and applies to every
number of taxa. We prioritized improving its exact exponential bound.

The repository's current `main` catalogue records a partial result through the
2018 `O*((1+sqrt(3))^n)` algorithm. Open PRs on `.5` and `.6` concern a modified
BUILD obstruction and common-outgroup triplet minimization. Their scopes do
not contain the general MinRS improvement proposed here.

## Primary sources checked on 29 November 2026

1. Jansson–Lemence–Lingas, *The Complexity of Inferring a Minimally Resolved
   Phylogenetic Supertree*, SIAM J. Comput. 41 (2012), 272–291,
   DOI [10.1137/100811489](https://doi.org/10.1137/100811489).
   Original question: Section 6, p. 289. Author PDF:
   <https://www.df.lth.se/~jj/Publications/minimally_resolved_tr8_SICOMP_2012.pdf>.
2. Jansson–Rajaby–Sung, *Minimal Phylogenetic Supertrees and Local Consensus
   Trees*, AIMS Medical Science 5 (2018), 181–203,
   DOI [10.3934/medsci.2018.2.181](https://doi.org/10.3934/medsci.2018.2.181).
   Section 3, Figure 2, Lemmas 2–4 and Theorem 1 were read. The method uses
   a `3^c` partition dynamic program, not an algebraic `2^c` subroutine.
   Author PDF:
   <https://www.df.lth.se/~jj/Publications/local_c_t10_AIMS_Medical_Science_2018.pdf>.
3. Semple, *Reconstructing minimal rooted trees*, Discrete Applied Mathematics
   127 (2003), 489–503,
   DOI [10.1016/S0166-218X(02)00250-0](https://doi.org/10.1016/S0166-218X(02)00250-0).
   Corollary 3.3 is the component characterization quoted and used by the
   2018 paper; the formal model follows that characterization.
4. Björklund–Husfeldt–Koivisto, *Set Partitioning via Inclusion–Exclusion*,
   SIAM J. Comput. 39 (2009), 546–563,
   DOI [10.1137/070683933](https://doi.org/10.1137/070683933).
   This is prior art for the generic weighted partition method, fully credited.
   Author PDF:
   <https://www.cs.helsinki.fi/u/mkhkoivi/publications/sicomp-2009.pdf>.
5. Björklund–Husfeldt–Kaski–Koivisto, *Fourier Meets Möbius: Fast Subset
   Convolution*, STOC 2007,
   DOI [10.1145/1250790.1250801](https://doi.org/10.1145/1250790.1250801),
   was checked as an alternative bounded-cost algebraic subroutine. The package
   instead gives its complete direct inclusion–exclusion formula.

Searches for MinRS with “subset convolution”, “inclusion-exclusion”, “2.414”,
and “2.415” found no existing MinRS application with this bound. This is a
bounded literature check, not a guarantee of novelty or current optimality.

## Established in this draft

- A concrete polynomial whose low coefficients count exact component partitions.
- Arbitrary slot-specific families and costs, allowing witness recovery without
  raising the exponential base.
- A `poly(n) 2^c` local computation with polynomial bit lengths.
- The exact global bound `sum_S 2^c(S) <= (1+sqrt(2))^n`.
- Correct treatment of a one-block merge in the presence of singleton taxa.
- Exact agreement with independent raw-tree optimization on the checked cases.

## Attempts and remaining work

The original `2^n` target and a direct graph-coloring reduction were not closed.
The obstacle in this route is that the local component families depend on the
parent subset; a single global zeta transform does not directly replace all
state-dependent transforms. We did not assume they were interchangeable.

Possible improvements would require either a sharper global count of the
state/component pairs or a shared transform across different parent subsets.
Further work includes a broader literature review and practical benchmarks.
The pinned Lean build and sandboxed Comparator with NanoDa passed for all nine
original targets.

The printed 2018 boundary condition was checked directly in Figure 2, p. 188.
We report the literal recurrence failure precisely, leaving the released
implementation's behavior unexamined. The correction preserves its reported
asymptotic bound.
