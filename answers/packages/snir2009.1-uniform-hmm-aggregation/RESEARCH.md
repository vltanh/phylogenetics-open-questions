# Relation to the NET-HMM question

[Snir and Tuller (2009)](https://doi.org/10.1142/S021972000900428X) describe an optimization procedure in Sections 2.2 and 2.3 and request faster heuristics in Section 4. The theoretical catalogue question `snir2009.1` is about that algorithmic design task. The neighboring `snir2009.2` asks for an empirical study.

* Pages 628 to 630 specify instantaneous transfers, branch length addition, tree emissions and path likelihoods. A normalized site likelihood averages over the root distribution. The initial state chooses the first tree, and the first column is emitted there. Equation (2) omits the first emission from its printed product. The forward interpretation of equation (3) requires it.
* Figure 3(b) illustrates transitions of Hamming distance at most one between switching codes. The initial state can reach every hidden state. Sparse masks can discard initial mass while retaining its contribution to both bounds.
* Figure 4 alternates transition estimation with an edge fit. A beam pass supplies a proposal from restricted posterior counts. Re-evaluation against the incumbent under the full-objective bounds tests whether the proposal increases likelihood. An analogous comparison can decide between fitted transfer additions.
* Page 637 gives a dense forward and backward cost quadratic in the number of hidden trees. The paper compares against sparse single-switch evaluation as well. A width cap reduces the number of sources expanded even relative to that sparse calculation when $b$ is small.

The implemented example uses contemporary transfers on terminal triples. Its optimum certificate is relative to the specified fitted candidates. Exhaustive topology generation, convergence of the source's EM scheme and statistical accuracy on biological data are separate issues.

## Related reductions

[Fujiwara, Sakurai and Kitsuregawa](https://doi.org/10.1145/1631162.1631166) study fast identification for a maximum-path objective. Here the interval brackets the full sum over paths. Decoding uses a separate sufficient condition.

[White, Mahony and Brushe](https://doi.org/10.1109/9.895565) study lumpability and filtering for hidden Markov models. [D'Angeli and Donno](https://doi.org/10.1016/j.aam.2013.04.007) study lumpability in chains on block structures. On the switching cube the rate families determine which generators must preserve the partition throughout fitting. These conclusions apply to a process on the full cube. The beam algorithm also accepts a chain specified directly on distinct tree states.
