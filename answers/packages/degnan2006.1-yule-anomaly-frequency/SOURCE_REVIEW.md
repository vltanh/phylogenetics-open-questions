# Source review and fidelity record

## Mathematical review

The authoring agent checked the density argument against a common labeled-path reference measure. A second research agent independently reviewed the model and confirmed:

- the current cross-population lineage count is bounded by the initial descendant cross count;
- the lower no-pre-root-merger event and upper path-density envelope combine through `B+D=choose(n,2) H`;
- a stopped-at-n, two-root-lineage Yule process gives independent waiting times of rates `2λ,...,(n−1)λ`, independent of shape;
- the resulting height law is the second-largest exponential order statistic;
- the max-ranking and squared-ranking recurrences and the integer Markov weight agree with the intended plane-tree/Yule interpretation.

The review corrected wording about the omitted order-statistic spacing: it is the final spacing of rate λ, not necessarily the largest realized spacing. It also caught the need for `noncomputable section` in the real-valued shared definitions before Challenge generation.

The source review did not construct the stochastic process in Lean. The paper and README explicitly separate the finite Lean theorems from their paper-level model bridges. The high-rate bound is credited to Kim–Rosenberg–Degnan (2020); the exact actual anomaly frequency remains open.

## Formal source checks

The drafts were compared with local Mathlib source for the logarithm inequalities, exponential identities, derivative monotonicity theorem, natural binomial-factorial identity, and positive-base power order lemmas. The shared definitions are copied verbatim into the independent Challenge, which imports only Mathlib. Solution statements are textually identical and invoke the corresponding library theorems. No solution `sorry`, `admit`, custom `axiom`, `unsafe`, or native-decide escape is present.

`check_package.py` and `sync_challenge_defs.py --check` perform structural checks only. They cannot establish elaboration or kernel correctness. No Lean compiler or comparator was run. In particular, elaboration/tactic/API mismatches can still be found when the pinned project is compiled; no result is represented as kernel-verified.

## Independent computational checks

`checks/verify.py` passed all recorded checks in `checks/results.json`. The verifier enumerates unordered shapes independently from the histogram recurrence and uses a separate exact MSC forest recursion to test the density envelope. These checks support the implementation and catch finite-instance errors; they are not substitutes for the all-n proofs.

The Python implementation uses exact rational arithmetic for all reported lower bounds. Decimal logarithm/exponential calls occur only in the diagnostic verifier. The CLI truncates displayed fractions downward to 18 decimal places, while the API keeps the complete rational values. No floating-point comparison controls a certificate.
