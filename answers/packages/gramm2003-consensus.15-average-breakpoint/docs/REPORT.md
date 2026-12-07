# Proof and verification scope

Gramm's model uses signed permutations of the same distinct genes and preserves the two distinguished endpoints. The budget \(d\) is the sum of breakpoint distances over \(k\) inputs. The algorithm works with repeated input orderings. The average-distance bound implies fixed-parameter tractability for each denominator proposed in Section 7.3. [Gramm, Sections 7.1 to 7.3](https://d-nb.info/973911271/34)

| Claim | Lean declaration | Scope |
|---|---|---|
| Frequency budgets | `frequency_bounds` | For an indexed profile of equal-cardinality adjacency sets, the omitted weight and the retained deficit each equal the total distance. They bound the medium and retained light edge counts. |
| Exchange inequality | `exchange_gain` | For a heavy added edge, the two incident losses and the loss of a light edge sum to strictly less than its weight. |
| Subset-table size | `table_bound` | The table count sums over medium-edge subsets and uses at most the capped number of components and a cubic port factor. |
| Dispersion | `dispersion_bounds` | The ordered pair sum lies between \(k\) times the optimum and twice that value. |

The manuscript proves that the extremity representation corresponds to signed orderings, that the heavy-edge exchange yields the stated path and cycle structure, and that the component recurrence attains the best feasible score. The Python solver uses predecessor pointers to reconstruct the signed ordering. Independent exact checks use oriented successor signatures, compare optima and budget rejection, and exercise cycles with long heavy-edge openings. The executable archive includes the pinned Lean project and Comparator configuration.

The pairwise dispersion gives a factor-two estimate for the optimum mean on any given profile. The growth of this quantity as real genomes are sampled is an empirical question.
