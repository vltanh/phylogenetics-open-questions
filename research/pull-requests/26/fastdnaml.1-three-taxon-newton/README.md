# A thirteen-site, three-taxon Newton trap

**Question:** `fastdnaml.1` (Olsen et al., 1994), the guarantee for Newton–Raphson branch optimization. **Status:** partial; new explicit likelihood certificate, mathematically reviewed Lean proof draft, uncompiled.

A completely observed alignment with **three taxa and thirteen sites** has two strict interior local likelihood maxima under K2P with transition/transversion ratio 3. Both fixed edges have Fourier coordinate `1/6`; the variable edge is `x = exp(-t/2)`. The alignment consists of nine `AAC`, two `AGG`, and two `ACT` columns.

One peak lies in `(83/1000, 21/250)`. Every point in that bracket has likelihood less than `1000/1001` times the likelihood at `x = 17/20`. At the peak the actual log-likelihood score vanishes and its derivative is strictly negative, giving a well-defined **suboptimal Newton fixed point**, both in Fourier coordinate `x` and ordinary branch length `t` by an explicit chain-rule transfer. A second strict peak lies in `(17/20, 43/50)`. All three edge lengths are finite and positive.

Repeating columns gives the obstruction at every length **13m**, with the certified likelihood ratio growing beyond `(1001/1000)^m`. A **52-site symmetric alignment** has exactly thirteen occurrences of each nucleotide in every taxon and retains the bad peak. Thus the example also has uniform empirical base frequencies.

## Deliverables

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Definitions](lean/ThreeTaxonNewton/Defs.lean), [finite-state model](lean/ThreeTaxonNewton/Model.lean), [calculus](lean/ThreeTaxonNewton/Analysis.lean), and [main certificates](lean/ThreeTaxonNewton/Main.lean).
- [Exact independent checker](checks/verify.py), [13-site FASTA](checks/alignment_13.fasta), and [52-site balanced FASTA](checks/alignment_52_balanced.fasta).
- [Palomar package](lean/palomar/ThreeTaxonNewton): Challenge, Solution, comparator configuration, and v0.4 metadata.

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`.

## What is established

The probability factors are computed from the actual four-state root sum:

`P(AAC) = 5(x² + 21)/6912`,

`P(AGG) = (667 + 217x − 84x²)/41472`,

`P(ACT) = 5(133 − 43x)/41472`.

The scaled likelihood is their numerator product with powers `9,2,2`. Its derivative has the sign of

`N(x) = 43344x⁴ − 225533x³ + 229356x² − 62727x + 3780`.

Rational endpoint signs and strictly negative derivatives on two disjoint brackets prove the two strict maxima. An explicit rational product upper bound proves the smaller peak is suboptimal. The proof does not assume arbitrary conditional-likelihood vectors, a bad optimum, or a root-finding oracle.

Dinh and Matsen [2017](https://doi.org/10.1214/16-AAP1240) already established K2P one-dimensional multimodality and universality; their realization argument gives a 255-edge upper bound for a resolved example. This package contributes the directly specified three-leaf, thirteen-site realization and exact certificates. It makes no minimum-site claim. The [1994 fastDNAml paper](https://doi.org/10.1093/bioinformatics/10.1.41) motivates the optimization question.

## Paper–Lean map

| Paper result | Main Lean declarations |
|---|---|
| Proposition 1: actual model and probability factors | `transition_stochastic`, `transition_semigroup`, `three_pattern_probabilities`, `likelihood_factorization`, `factors_pos` |
| Derivative and log-score identities | `hasDerivAt_scaledLikelihood`, `hasDerivAt_logLikelihood` |
| Theorem 2: two peaks, bad Newton fixed point, quantitative gap | `two_interior_peaks`, `suboptimal_newton_fixed_point`, `suboptimal_branch_length_newton_fixed_point`, `quantitative_interval_gap` |
| Corollary 3: arbitrarily long alignments | `replicated_quantitative_peak` |
| Proposition 4: uniform empirical frequencies | `balanced_base_counts`, `balanced_likelihood`, `balanced_suboptimal_peak` |

## Verification status

**Performed:** mathematical derivation, independent rederivation of the model and quartic, static source review, and exact rational Python verification. The independent checker verifies the root-sum identities, likelihood derivative, positivity/monotonicity bounds, strict rational height gap, three stationary roots in `(0,1)`, and the 52-column balance certificate.

**Pending:** Lean compilation, kernel verification, axiom audit, and Comparator execution. The user requested proof drafts without requiring compilation. Accordingly, “verified” here refers only to the mathematical and independent exact checks; the Lean code is explicitly an **uncompiled proof draft**. The proof library and Solution contain no admissions or problem-specific axioms; intentional Challenge holes are specifications.

The Challenge imports only the theorem-free canonical `Defs.lean`, and the Solution independently restates its targets. No theorem-proving library is imported by the Challenge.

```sh
python3 checks/verify.py
python3 lean/scripts/check_package.py
cd lean
lake update
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/ThreeTaxonNewton/comparator.json
```

Lean and Mathlib are pinned to `v4.37.0-rc1`. Comparator must be available in the verification environment. The package is prepared for a later build and Palomar review; no submission or acceptance is claimed.

## Remaining scope

The Newton maps in the paper are `x − S(x)/S′(x)` in Fourier coordinate and `t − J′(t)/J″(t)` in ordinary branch length, where `J(t) = log L(exp(−t/2))`. The result refutes a universal guarantee for either explicitly defined iteration. It does not claim to execute or refute every safeguard of fastDNAml, analyze optimization of the other two branches, prove a basin of attraction, or settle general edge-length optimization. The full catalogue row remains **partial**.

## Credits and license

The-Anh Vu-Le directed the work; OpenAI Codex agents developed the witness, proofs, code drafts, and manuscript. No independent human review or source-author endorsement is claimed. Apache-2.0; see the repository [LICENSE](../LICENSE).
