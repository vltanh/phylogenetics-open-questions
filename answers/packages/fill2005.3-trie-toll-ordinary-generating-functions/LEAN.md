# Draft Lean statements

The real-valued mean is represented by the sum of binomial occupancy expectations for all finite prefixes, using the identity proved in the paper's first proof. The Lean draft starts from that expression. The paper verifies its interpretation as an actual expectation under the independent-key probability model. The generating functions and profiles are defined by the paper's series. The lattice span requires a positive common span and maximality. The ordinary generating function $C$ is recovered from the geometric mean by the same change of variable as in the paper.

| Paper | Lean declaration in TrieTolls | Unfinished proof |
| --- | --- | --- |
| Theorem 1 | mean_recurrence | Sum regrouping for the mean recurrence, and uniqueness by induction |
| Theorem 1 | ordinary_geometric_transform | The binomial–geometric summation and exchanges of summation |
| Theorem 2(i) | superlinear_limit | Factorial-moment bounds and dominated convergence for prefix sums |
| Theorem 2(ii) | linear_limit | Elementary renewal estimate and summable errors for the linear toll |
| Theorem 2(iii) | nonarithmetic_limit | Nonarithmetic key renewal theorem, Beta and Gamma integrals, and occupancy approximation |
| Theorem 2(iii) | arithmetic_limit | Arithmetic key renewal theorem, periodization, and the Gamma multiplier |

All six proof bodies are placeholders. The Palomar Challenge deliberately uses the same six theorem statements with placeholders and the Solution forwards each statement to the corresponding library declaration. The library and the Challenge copy the definitions verbatim. Lean, Lake, and Comparator have yet to be run. Mathlib and its transitive dependency commits are recorded in the standalone project's manifest.
