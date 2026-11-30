## Partial: exact species-split moves for O'Meara's published score

O'Meara's 2010 search samples only a fraction of the possible splits of a species. This contribution studies the exact best split and supplies both a complexity obstruction and an exact restricted oracle.

### Claimed results

- The published total-locus-normalized score on arbitrary triplet loci is an exact signed graph-cut objective.
- A two-locus-per-edge construction reduces simple unweighted Max Cut at the original default weight `1/2`; the optimum is `(m−MaxCut(G))/(2m)`. The split decision problem is NP-complete, already when each locus contains three distinct samples.
- The represented-locus denominator used by Brownie is also NP-hard at default weight: add `m²+1` disjoint edges and use threshold `t/[2(M−t)]`, where `M=m²+m+1` and `t=m−K`. Low score forces clone agreement, and a strict rational gap recovers the original cut threshold.
- A cover of `k` vertices of the negative-coefficient graph yields an exact algorithm with at most `(n−1) 2^k` ordinary minimum-cut calls. Includes a rational Python implementation.

### Prior-work search and scope

Repository audit found no earlier approach to this question across accessible branches, historical text blobs, and all-state PR history. Literature already answers related duplication-only bipartition questions (Ouangraoua–Swenson–Chauve and later cut algorithms) and fixed-guide-tree search for a different Bayesian score (Fujisawa–Aswad–Barraclough 2016). These are credited, not reclaimed. No matching combined-score result was found in the primary-source search.

**The broad question remains Partial.** The two reductions cover both total-locus and per-species represented-locus denominators with exact neutral probability. Finite-precision execution and a realized Monte Carlo lookup table are not covered. General gene trees and empirical heuristic improvements remain open here.

### Deliverables and validation

One self-contained question directory contains the paper/PDF, complete Lean source draft, matching standalone Challenge/Solution, comparator, v0.4 metadata, deterministic Palomar archive, exact solver, source audit, and independent checks. The Lean proof covers finite score identities and reduction equivalence; the cited Max-Cut complexity theorem and standard flow algorithm are not formalized.

Independent checks passed: 4,306 graph-gadget colorings and 1,280 signed-cut comparisons; solver checks passed another 1,488 literal-score comparisons, 56 arbitrary-profile optima, and 63 graph-profile optima. Definitions and all 44 Challenge/Solution signatures match. The continuation adds 808 represented-locus literal-score comparisons, 28 reference optima, and independent checks of 136 literal profiles, 56 padded witnesses, 2,736 padding-count cases, and 465 rational gaps. Metadata validates against the official schema.

**Lean source-reviewed, not compiled.** No kernel-check, comparator run, human peer-review, external submission, or acceptance is claimed. Suggested labels: `Partial`, `Claimed`, `theoretical`.
