# Pseudocount dilution and local-alignment approximation hardness

**Question:** [`akutsu2000.2`](https://doi.org/10.1145/332306.332311), on the effect of pseudocounts on the approximability of ungapped local multiple alignment.

**Result:** Adding any fixed nonnegative rational pseudocount mass proportional to the scoring background preserves the published no-PTAS result, unless P = NP. The argument extends to effectively sublinear rational mass schedules of polynomial numerical height. It already applies to binary sequences with uniform background and unrestricted motif length.

The reduction is a **PTAS reduction**, with replication depending on the requested accuracy. This package does not claim an L-reduction, MAX-SNP-hardness, or a classification of all pseudocount conventions.

## The quantitative result

Write `IC(p)` for the average column KL divergence from a positive background `q`, and `IC_eps(p)` for the same score after replacing each column by `(1-eps)p + eps q`. For every nonnegative profile and `0 <= eps <= 1`,

\[
(1-\epsilon+\epsilon\log\epsilon)\,\operatorname{IC}(p)
\le\operatorname{IC}_{\epsilon}(p)
\le(1-\epsilon)\,\operatorname{IC}(p).
\]

The lower bound is multiplicative and independent of the smallest background frequency. It remains useful when the optimal score tends to zero. The scalar inequality behind it has the best possible coefficient, attained at scalar input zero.

Replicate every original input row `r` times. Each copy remains free to choose its own feasible substring start. Convexity rounds any such solution to one common start per original row without lowering the smoothed score. A smoothed `(1-eta)` approximation therefore yields an original alignment `y` satisfying, for every original feasible alignment `z`,

\[
(1-\epsilon)\operatorname{IC}(y)
\ge (1-\eta)(1-\epsilon+\epsilon\log\epsilon)\operatorname{IC}(z).
\]

Choosing `eta = delta/2`, `eps <= delta^2/16` yields a `(1-delta)` approximation. For fixed mass `alpha`, it suffices to take

\[
r=\max\{1,\lceil16\alpha/\delta^2\rceil\}.
\]

For each fixed accuracy this only multiplies the explicit input size by a constant. Exact score comparisons use integer products for the binary uniform-background subproblem, so the reduction does not need an exact-real oracle.

## What is supplied

- `docs/paper.tex`, `docs/paper.pdf`: mathematical draft, source context, proof, bit-complexity argument, and remaining questions.
- `lean/AkutsuPseudocount/{Defs,Scalar,Clone,Transfer}.lean`: definitions and complete Lean proof drafts.
- `lean/palomar/AkutsuPseudocount/`: independent Challenge, Solution, Comparator configuration, and v0.4 metadata.
- `algorithm.py`: exact deterministic collapse of independently chosen binary copies; this is the reduction's rounding step, not an optimizer for the original hard problem.
- `checks/`: exhaustive finite checks, source consistency audit, theorem map, and deterministic packaging script.
- `submission.zip`, `SUBMISSION.json`: portable submission package and archive digest. No external submission has been made.

## Verification status and formal scope

**Reviewed draft, uncompiled.** No Lean compilation, kernel checking, transitive axiom audit, Comparator run, or NanoDa run was performed. The library and Solution contain no intentional proof holes. The standalone Challenge contains 22 intentional theorem placeholders.

All seven numbered mathematical statements have matching targets. The Lean model includes actual bounded substring starts and a product row index for copies. The paper's computational consequence imports [Akutsu–Arimura–Shimozono, Theorem 4.1](https://www.jstage.jst.go.jp/article/imt/2/2/2_2_514/_pdf). The external hardness theorem, polynomial-time Turing-machine model, and elementary operation/bit counts are not themselves formalized. This is not a kernel-verified APX-hardness proof.

Executed checks cover all 120 multisets of three binary strings of length three, motif width two, two independent copies, and masses `0`, `1/2`, and `2`:

| Check | Cases |
|---|---:|
| Independently selected replicated alignments | 23,040 |
| Exact integer group-rounding comparisons | 69,120 |
| Equality of original-profile and replicated optima | 360 |
| Quantitative approximation-transfer inequalities | 38,144 |
| Scalar analytic grid | 182 |
| Exact rational count/pseudocount identities | 1,045 |

These finite and numerical checks support the draft; they do not establish the infinite theorems.

## Using the exact collapse implementation

```python
from fractions import Fraction
from algorithm import collapse_copies

rows = ["001", "101", "011"]
starts = [[0, 1], [1, 0], [0, 0]]  # independent choices in two copies of each row
result = collapse_copies(rows, starts, width=2, alpha=Fraction(1, 2))
print(result["starts"])
assert result["final_key"] >= result["initial_key"]
```

The mass stays fixed on the replicated instance while rounding. If the returned original frequencies are scored with the same smoothing fraction, their mass is `alpha / copies`; for the approximation reduction, score the returned alignment with **pure IC**.

Run the supplied non-Lean checks from this directory:

```sh
python checks/verify.py
python checks/verify_sources.py
python checks/package.py
```

## Theorem correspondence

| Paper | Lean library statements |
|---|---|
| 1. Scalar dilution and best scalar coefficient | `scalar_smoothing_lower`, `scalar_smoothing_upper`, `scalar_coefficient_optimal`, `dilutionCoeff_nonneg`, `dilutionCoeff_sqrt_lower` |
| 2. KL and information sandwich; normalization | `relativeEntropy_smoothing_bounds`, `relativeEntropy_eq_standard`, `LocalInstance.profile_normalized`, `information_smoothing_bounds` |
| 3. Convexity and rounding | `information_convex`, `smoothedInformation_convex`, `round_one_group`, `round_groups` |
| 4. Feasible replication and collapse | `LocalInstance.lift_profile`, `LocalInstance.round_copies` |
| 5. Exact approximation transfer | `LocalInstance.transfer_approximation` |
| 6. Tolerance, mass threshold, exact pseudocount identity | `dilutionCoeff_tolerance`, `LocalInstance.transfer_tolerance`, `dilution_mass_threshold`, `replication_mass_threshold`, `count_smoothing_identity` |
| 7. Square-root-sized schedule threshold | `square_root_mass_threshold` |

## Remaining scope and prior work

The 2000 question is repeated in Section 6 of the authors' [2007 expanded paper](https://www.jstage.jst.go.jp/article/imt/2/2/2_2_514/_pdf). That paper supplies the binary uniform-background unsmoothed hardness premise. The use of pointwise generator inequalities follows the established [functional-domination approach to divergence inequalities](https://arxiv.org/abs/1508.00335); the package makes no claim to invent that technique.

The reduction leaves linear or superlinear total mass, priors not proportional to the scoring background, alignment-dependent pseudocounts, integrated Bayesian scoring, and positive approximation algorithms open. It uses unrestricted motif length and does not imply hardness for fixed short motif length. The catalogue should record a **partial resolution**, with these restrictions explicit.
