# Exponential eventual padding thresholds for common-mechanism likelihood

Question: [`tuffley1997.3`](../../questions.tsv), Tuffley and Steel (1997), Section 7, p. 606.

**Result.** On four taxa, take `m+1` copies of `1100` and `m` copies each of `1010`, `1000`, and `0100`. For every integer `m ≥ 100`, adding `2^m` copies of `0000` still leaves the unique maximum parsimony tree strictly worse in likelihood than an explicit competing quartet. Consequently, every uniform **eventual** sufficient padding threshold at original length `L = 4m+1` exceeds `2^m = 2^((L−1)/4)`. No polynomial threshold can have that property, even with four taxa.

**Scope.** This resolves the polynomial *uniform eventual threshold* formulation negatively. It does not prove that every smaller padding count fails, or exclude a rule selecting a specially chosen successful polynomial count without an eventual guarantee. The catalogue's broader question should retain that distinction. Likelihood hardness was already proved by Roch and others; this package does not claim a new hardness proof.

**Verification status.** Mathematical and Lean source audits, exact independent finite computations, and paper/statement comparison are complete. **Lean has not been compiled or kernel checked**, as requested. The project and Solution contain no `sorry`, `admit`, or added `axiom`; the independent Challenge has nine deliberate benchmark targets. This is a verified-at-source draft, not a claim of machine-checked proof. Palomar files are packaged, but Comparator and Palomar submission have not been run.

## Main theorem

The model is the common-mechanism binary symmetric model, with one parameter vector `p ∈ [0, 1/2]^5` shared by every site. Pendant edges are ordered by taxa 1–4, followed by the internal edge. There are three quartets:

| Quartet | Parsimony score, including any number of constants |
|---|---:|
| `T1 = 12\|34` | `5m+1` |
| `T2 = 13\|24` | `5m+2` |
| `T3 = 14\|23` | `6m+2` |

At `N = 2^m`, put `t = m/N`. The admissible competitor on `T2` is

```
p* = (2t, 2t, 0, 0, t).
```

For every admissible `p` on `T1`, the draft proves

```
likelihood(T1, m, N, p) < likelihood(T2, m, N, p*).
```

Thus even the weaker recovery condition that *some* likelihood maximizer has the unique MP topology fails. A guarantee requiring *every* ML tree to be MP also fails.

Likelihood is normalized by multiplying every site probability by two; the common factor cancels in comparisons. The code explicitly sums the actual five-edge flip histories and proves its event tables agree with the topology and leaf-state maps. No assumed model-to-likelihood bridge or assumed likelihood envelope is hidden in the main theorem.

## Proof ingredients

For the MP quartet, let `q` be the sum of the five edge probabilities. Exact history bounds give

```
F · G · S1 · S2 ≤ (4/3125) (q + 5q²)^5.
```

The coefficient comes from the sharp inequality

```
a b e (a c + b d) ≤ (4/3125) (a+b+c+d+e)^5.
```

Two applications of five-variable AM–GM, according to whether `a ≥ b` or `b ≥ a`, prove it. Equality occurs in the ratio `(2,1,1,0,1)`.

If `q ≤ 1/1000`, the constant pattern probability is at most `exp(−999q/1000)`, and the remaining optimization is the exact bound on `q^k exp(−vq)`. If `q ≥ 1/1000`, a finite Bernstein certificate gives a constant pattern probability at most `4999/5000`. This controls the full parameter cube.

The competing vector has exact normalized likelihood

```
V(m,N) = 4 · 16^m · (m/N)^(5m+2)
         · (1−2m/N)^(2N+4m) · (1−m/N)^(N+3m+1).
```

Elementary logarithmic inequalities show that it beats both envelopes at `N=2^m`, for every `m≥100`. No numerical optimization or asymptotic approximation is used in the main theorem. The standard limit `m^d/2^m → 0` is used only for the no-polynomial-threshold corollary.

## Files

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Definitions](lean/Padding/Defs.lean): actual quartet model, edge histories, parsimony, likelihood, and threshold predicates.
- [Finite calculations](lean/Padding/Finite.lean): event correctness, exact moments, bounds, score table, and witness likelihood.
- [Global envelopes](lean/Padding/Bounds.lean): sharp homogeneous bound and likelihood upper bound on the entire parameter cube.
- [Scalar comparison](lean/Padding/Scalar.lean): explicit separation for all `m≥100` and exponential domination of polynomials.
- [Main results](lean/Padding/Main.lean): unconditional conflict and threshold consequences.
- [Independent checks](checks/verify.py) and [recorded results](checks/verification.json).
- [Challenge](lean/palomar/Padding/Challenge.lean), [Solution](lean/palomar/Padding/Solution.lean), [Comparator configuration](lean/palomar/Padding/comparator.json), and [formalization metadata](lean/palomar/Padding/formalization.yaml).

## Paper–Lean correspondence

All declarations below use namespace `Padding`; the nine Palomar targets are repeated verbatim in `PaddingChallenge`.

| Paper claim | Lean declaration(s) |
|---|---|
| Theorem 1: strict conflict at `N=2^m` | `exponential_conflict`, `no_recovery_at_padding` |
| Corollary 2: threshold and no polynomial threshold | `eventual_threshold_lower`, `no_polynomial_threshold` |
| Finite edge process | `event_correct` |
| Lemma 3: finite bounds and parsimony | `site_bounds`, `constant_small_bound`, `constant_global_bound`, `single_site_bound`, `incompatible_bound`, `incompatible_inflated`, `parsimony_values` |
| Lemma 4: sharp degree-five inequality | `homogeneous_bound`, `homogeneous_sharp` |
| Block bound and Lemma 5: full likelihood envelope | `block_bound`, `pow_exp_bound`, `likelihood_upper` |
| Lemma 6: exact competing likelihood | `witness_valid`, `witness_likelihood` |
| Lemma 7: explicit scalar separation | `power_padding_bound`, `log_lowerWitness_bound`, `log_smallUpper_bound`, `log_largeUpper_bound`, `scalar_separation` |

The paper's references supply historical background, not unproved phylogenetic premises in the formal statements. General real analysis and AM–GM come from Mathlib. The original 1997 full text was not available through the retrieved sources; its problem statement was taken from the supplied catalogue, with the sufficiently-large-padding interpretation independently confirmed in Roch's thesis and the later Scotland–Steel paper.

## Reproduction

From this directory:

```sh
python -m pip install -r checks/requirements.txt
python checks/verify.py
```

The checker verifies all 480 topology/character/mask acceptance decisions, 15 independent pruning polynomial identities, 32 exact Bernstein coefficients, parsimony scores, moment identities, the explicit witness, and the algebra behind the sharp homogeneous bound. It also checks the scalar inequalities at `m = 100, 101, 128, 256, 1000`; these samples support the all-`m` proof but do not replace it. At `m=100`, the competing log likelihood exceeds the small-parameter log envelope by approximately `70.6957`.

It checks identical model/scalar definition copies and all nine identical library/Challenge/Solution target statements. It scans proof files for placeholders and added axioms. These are source checks, not elaboration or kernel verification.

The pinned project follows the reference layout: Lean and Mathlib `v4.37.0-rc1`, with the reference's immutable dependency manifest. A future validation run may use the Lake project and `lean/scripts/Audit.lean`; no such run was performed here. The comparator permits only `propext`, `Quot.sound`, and `Classical.choice`. The inferred transitive axiom list remains unverified until Lean is run.

## Sources and remaining questions

- Tuffley and Steel (1997), [doi:10.1007/BF02459467](https://doi.org/10.1007/BF02459467): original relation and question.
- Roch (2006), [doi:10.1109/TCBB.2006.4](https://doi.org/10.1109/TCBB.2006.4): prior hardness through an approximate relation.
- Roch (2007), [thesis, Chapter 3](https://people.math.wisc.edu/~roch/research_files/thesis.pdf): explicit explanation of exponential exact-recovery padding versus polynomial approximate padding.
- Scotland and Steel (2015), [doi:10.1093/sysbio/syv008](https://doi.org/10.1093/sysbio/syv008), p. 498: common-mechanism and sufficiently-large-constant-proportion interpretation.

The sharp exponential rate of the eventual threshold, the behavior at smaller padding counts, and possible nonmonotonicity are not settled here. The draft should receive independent human review and later kernel verification before being represented as a completed formal proof.

## Attribution

The proof development, source audit, independent checks, and draft text were prepared by parallel OpenAI Codex agents using GPT-6 Astra Pro. No human line-by-line review, original-author endorsement, or accepted Palomar submission is claimed.
