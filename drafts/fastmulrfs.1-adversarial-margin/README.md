# FastMulRFS: rate regions and a small-adversary counterexample

Question **`fastmulrfs.1`** asks whether the 2020 FastMulRFS consistency guarantee survives sufficiently rare adversarial gene duplication and loss. **Catalogue status: Partial.** This directory gives explicit sufficient regions and a **Claimed** counterexample to an absolute positive adverse-probability threshold.

## Claimed absolute-threshold obstruction

Keep the seven-taxon species tree `S=(g,(a,(b,(c,(d,(e,f))))))` fixed. For every real `C≥10000`, start with one root gene, use pure birth with integrated rate `5 log C` on the ordinary branch ancestral to the six ingroup taxa, use zero rates on other internal branches, and use terminal survival probabilities `C⁻⁶` in the ingroup and `C⁻⁷` for the outgroup. These are finite branch-dependent birth–death parameters admitted by the source model.

The rival `B=(g,(a,(b,((c,d),(e,f)))))` has strictly greater expected compressed RF score. Under IID families and the published complete-family search-space rule, **the probability that FastMulRFS returns `S` tends to zero**. After empty families are discarded, the adverse-family probability is at most

`324/C³ + 4/C⁶ → 0`.

The mechanism is a thinned ancestral Yule genealogy. Exact enumeration of 2,700 ranked histories gives split probabilities `11/75` for a prescribed 2|4 split and `2/25` for a prescribed 3|3 split. The six-distinct-species contribution favors `B`; smaller species sets cancel by exchangeability. A coupling bounds all finite-parameter defects by `16/C⁷`, leaving a strictly positive score gap. A complete rival witness has explicit positive probability, so the constrained search space does not rescue `S` asymptotically.

This refutes a bound on adverse probability alone, even for a fixed topology. A threshold relative to informative signal, and general consistency under globally homogeneous rates, remain open. No vanishing adverse bound is claimed after filtering for complete coverage or at least four represented species; the bound uses the raw or nonempty-family law.

```sh
python3 checks/counterexample.py
```

**Formal boundary:** the four new numbered results prove finite split, marginal, probability and estimator statements under the fully listed `SingletonYHKContract`. The paper separately derives that contract for the concrete continuous-time process using classical pure-birth transitions, independent branching, and YHK sampling/exchangeability. Lean does not construct the CTMC or prove its pushforward contract. Partial-family cancellation, the six-tip advantage, the defect inequality and actual-selector inconsistency are derived in source; no positive score drift is assumed.

## Explicit rate certificate

A single traversal computes `U=P(K)`, `V=P(F)`, `J=P(W)`, and `I=P(K∩F)`. Here `K` permits at most one surviving lineage at each internal species boundary, `F` means no losses, and `W` is `K` with all species retained. Hidden within-edge events and arbitrary terminal copy genealogies are allowed.

**FastMulRFS is consistent whenever `U + V + J − I > 1`.** The complete-witness probability is at least `J`, and the adverse probability is at most `Q=1−U−V+I`. These four numbers are explicit functions of every branch's duplication rate, loss rate and duration. The region contains neighborhoods of every finite point on either rate axis. It survives discarding extinct or incomplete families.

The process starts with one lineage above an optional stem. A zero-length stem initializes it at the species root; a positive stem can generate arbitrary root copy counts, which the calculation integrates. Arbitrary prescribed initial multiplicity is outside this theorem.

In the paper's homogeneous quartet example with `λ=0.25`, `μ=0.10`, `J≈0.298625` and `Q≈0.263904`, so the margin is positive although the simpler condition `U+V>1` fails. Adverse histories have positive probability at these same parameters.

```sh
python3 checks/birth_death.py --model checks/birth-death-example.json
```

The executable uses ordinary floating point; near-boundary results require higher-precision or interval evaluation. The mathematical condition is a strict real inequality. The traversal uses O(n) real arithmetic/exponential evaluations and no copy-count truncation.

## Further results

Let `p` be the probability that a compressed, complete family equals the true species tree, and `q` the probability that a family contains an incompatible split.

- **IID consistency for `p > q`.** The actual constrained FastMulRFS estimator has error probability at most `(1 - p - q + 2 sqrt(pq))^m` when `q > 0`, and at most `(1-p)^m` when `q = 0`. There is no multiplier for the number of species or competing trees.
- **Independent nonidentical families.** For any common tilt `0 < z ≤ 1`, the error is at most `∏ᵢ(1-pᵢ-qᵢ+pᵢ z+qᵢ/z)`. The finite product law is constructed from actual family observations; categories are derived from those observations.
- **Weighted deterministic certificate.** If complete true-family weight exceeds adversarial-family weight, the true tree is uniquely optimal and appears in the allowed search space. More strongly, it suffices that **each true split's complete compatible witness weight** exceeds total adversarial weight; witnesses may be different unresolved families.
- **Necessary information condition.** An explicit duplication-only quartet process has no-event probability `pᵢ=1/(i+2)^2` and zero adversarial probability. The chance of all-star compressed data after `m` genes is exactly `(m+2)/(2(m+1)) ≥ 1/2`. Two distinct species trees yield the same all-star data, preventing any selector from being consistent for both. Positive information probability for every gene is insufficient without accumulation.
- **Sharpness of the probability summary.** A mixture of actual no-event, complementary-loss, and duplication-only histories has expected quartet-score gap exactly `p-q`. This is sharpness over mixtures of valid histories, not a claim about every fixed homogeneous birth–death parameter model.

The score bounds allow missing taxa, unresolved compressed families, and unbounded original gene-copy counts. The tree-to-split representation, published multree reduction, and exact constrained optimization are cited background. The formal estimator theorem states the same optimization and search-space guarantee explicitly.

## Status

**All 82 original targets compiled and kernel-checked (2026-12-01).** The exhaustive audit checks 1,107 public/private/generated declarations; actual verified con-ron (17,559 exported declarations), NanoDa and Lean accept. [Current audit](AUDIT.md) · [Fidelity](checks/source-fidelity.json) · [Portable evidence](checks/integration-evidence). The manuscript's fourteen numbered results are paired with source proofs, and 82 standalone Challenge/Solution targets match exactly. Proof files contain no `sorry`, `admit`, custom axiom, or `native_decide`; only the Challenge has deliberate proof placeholders. The original results and rate extension were independently reviewed. The original and repaired mathematical/source routes were reviewed; the current PDF and portable evidence are refreshed.

The full pinned build, all original targets, exhaustive standard-axiom audit and actual con-ron/NanoDa/Lean checks passed. No external Palomar submission or acceptance is claimed. Specialist novelty review and human mathematical review remain pending. The broad catalogue question is **Partial**; the specified absolute-threshold obstruction is **Claimed**, with the paper/formal scope boundary above.

## Paper and formalization

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Definitions](lean/FastMulRFS/Defs.lean), [split influence](lean/FastMulRFS/Splits.lean), [profile certificates](lean/FastMulRFS/Robustness.lean), [probability bounds](lean/FastMulRFS/Probability.lean), [actual estimator transfer](lean/FastMulRFS/Estimator.lean), [literal genealogies](lean/FastMulRFS/Examples.lean), [decision-theoretic obstruction](lean/FastMulRFS/Obstruction.lean), [capped-history compression](lean/FastMulRFS/BoundaryHistory.lean), and [rate/ascertainment certificates](lean/FastMulRFS/BirthDeath.lean).
- Counterexample [pure definitions and explicit contract](lean/FastMulRFS/CounterexampleDefs.lean), [literal trees/counts](lean/FastMulRFS/CounterexampleTrees.lean), [thinning](lean/FastMulRFS/CounterexampleThinning.lean), [coupling/rate bounds](lean/FastMulRFS/CounterexampleGap.lean), [split expectations](lean/FastMulRFS/CounterexampleExpectation.lean), [selector exclusion](lean/FastMulRFS/CounterexampleEstimator.lean), and [main transfer](lean/FastMulRFS/CounterexampleMain.lean).
- [Exact target list](checks/targets.json), [Challenge](lean/palomar/FastMulRFS/Challenge.lean), [Solution](lean/palomar/FastMulRFS/Solution.lean), [Comparator configuration](lean/palomar/FastMulRFS/comparator.json), and [v0.4 metadata](lean/palomar/FastMulRFS/formalization.yaml).
- [Audit and source record](AUDIT.md), [submission instructions](SUBMISSION.md), and [question checkpoint](QUESTION.md).

## Verification

```sh
python3 checks/verify.py
python3 checks/birth_death.py
python3 checks/counterexample.py
python3 checks/audit.py
python3 checks/package.py
```

The independent checkers record 450 restrictions, 6,750 influence comparisons, 27,000 profile comparisons, 727 exact rational probability checks, five literal multree checks, and 101 telescoping products; 192 independent Markov-generator comparisons, six whole-tree probability comparisons, and 15,000 explicit genealogies; and the new 2,700 YHK histories, all 128 species restrictions, 63 partial-species histograms, 36 exact PGF checks, and three rational parameter cases. These computations do not replace the general proofs. Classical process identities are explicit background contracts. No continuous-time Markov-chain construction, formal runtime bound, or floating-point certification is claimed.

To reproduce the completed pinned verification:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=../checks/integration-evidence/comparator-both.json
```

Lean and Mathlib are pinned to `v4.37.0-rc1`; the exact manifest follows the reference project. Comparator keeps its usual sandbox and standard permitted axioms. The package archive includes all source files, the manuscript, metadata, check scripts, and a checksum manifest.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex agents drafted the mathematics, Lean source, paper, checks and package, with separate mathematical/source review. This draft does not imply endorsement by the original authors. Apache-2.0, as in the parent repository.
