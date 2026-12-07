# Lean verification

The formal model takes supplied single-column likelihoods and allows each hidden state to represent a structural class and rate pair. The solution proves positivity and normalization of the prior, the likelihood ratio and the neutral-contact forward recurrence. It also proves exact elimination for a complete order, exact evaluation of both model sums, the arithmetic replacement bound, and the bound on factor scopes by induced graph width.

For the synthetic two-rate hardness instance, Lean proves the emission formula and checks positivity and validity of the supplied likelihoods and kernels. The existence of a width-two order for all noncrossing contact graphs, the continuous-time realization of the kernel, the integer recovery and rational bit bound, and the complexity-class reduction are manuscript results. The exact Python checks replay the recovery and bit bound and enumerate the noncrossing graph widths on finite examples.

Within `lean/` or the root of the standalone archive, run `lake build` and `lake env lean scripts/Audit.lean` using the pinned toolchain. The Comparator configuration at `palomar/ContactField/comparator.json` specifies the declarations and external kernels. The `formalization.yaml` file in the same directory maps each declaration to its manuscript statement.
