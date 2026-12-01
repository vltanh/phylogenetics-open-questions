# The one-third binet guarantee remains sharp on dense thin inputs

**Question:** `vaniersel2017.4`. **Status:** the guaranteed-fraction part is settled negatively; improving approximation ratios relative to the optimum remains open. Lean proofs are source-audited drafts, uncompiled.

The [paper](docs/paper.pdf) proves that for every `ε > 0` and every sufficiently large number `n` of taxa, some dense thin binet collection has fewer than

`(1/3 + ε) · binom(n,2)`

agreements with **every binary phylogenetic network**, including networks of arbitrary level. Thus the original authors' one-third guarantee cannot be improved to a larger uniform constant by restricting to thin inputs. The obstruction already holds for dense inputs, which specify exactly one of the three binary level-1 binets on every pair.

## Argument and finite certificates

Published Theorem 3 and Lemma 4 of [van Iersel, Moulton, de Swart, and Wu (2017)](https://doi.org/10.1007/s11538-017-0275-4) reduce the required graph profiles to triangle-only binary expressions. An explicit prefix code covers all `n`-leaf expressions using

`M = (n+2)^(2n−1)`

codes. The proof permits repeated labels and malformed codes, so it bounds a larger candidate class. It does not require exact network enumeration or the unfinished counting question `vaniersel2017.2`.

For `N = binom(n,2)`, real `a > 1`, and an integer `k`, the exact inequality

`M · (a+2)^N < 3^N · a^k`

certifies a dense thin input on which every binary network has at most `k−1` agreements. A uniformly random ternary input fails this conclusion with probability at most `M · (a+2)^N / (3^N · a^k)`. The finite count derives this bound by expanding a product of coordinate sums.

The asymptotic proof uses `a=1+ε` and establishes a positive logarithmic margin. It proves that the explicit code entropy `(2n−1) log(n+2)` is negligible compared with `N`, then applies the finite certificate with `k=ceil((1/3+ε)N)`.

The exact checker includes these existence certificates:

| Taxa | Pairs | Moment base | Maximum agreements | Failure probability below |
| --- | --- | --- | --- | --- |
| 500 | 124,750 | 98/51 | 61,127 | `2^(-425)` |
| 1,000 | 499,500 | 18/11 | 224,774 | `2^(-1145)` |
| 2,000 | 1,999,000 | 42/29 | 839,579 | `2^(-3135)` |

These certificates do not store a particular large input or efficiently certify the optimum of a sampled input. No computational hardness claim follows from the extremal guarantee result.

## Contents and reproduction

- `docs/paper.tex`, `docs/paper.pdf`: manuscript with proofs, background transfer, and scope.
- `lean/ThinBinets/Defs.lean`: ternary words, actual agreement counts, binary expressions, prefix decoder, and moment margin.
- `lean/ThinBinets/Counting.lean`: finite exponential count and constructive prefix cover.
- `lean/ThinBinets/Asymptotic.lean`: positive margin, negligible entropy, exact power certificate, and asymptotic one-third obstruction.
- `lean/palomar/ThinBinets/`: independent Challenge, matching Solution, Comparator configuration, and v0.4 metadata.
- `checks/verify.py`, `checks/verification.json`: independent exact finite checks and results.
- `submission.zip`: prepared Palomar source package; not submitted.

```bash
python checks/verify.py
python lean/scripts/check_alignment.py
```

The checks pass 24 finite moment identities, 66 bad-word inequalities, and 10,465 prefix roundtrips, and compare large integers for the displayed certificates. Their exact results are recorded in `checks/verification.json`. They corroborate the proof and do not replace its all-size argument.

The remaining machine-verification steps are:

```bash
cd lean
lake update
lake build
lake env lean scripts/Audit.lean
# Run Palomar Comparator using palomar/ThinBinets/comparator.json.
```

Lean and Mathlib are pinned to `v4.37.0-rc1`. The library and Solution contain no admitted proofs or added axioms. The Challenge contains exactly twelve intentional theorem placeholders. **Compilation, kernel checking, and Palomar comparison have not been run.**

## Paper–Lean correspondence

All declarations below are in `ThinBinets`; the submitted wrappers use `ThinBinetsChallenge`.

| Paper statement | Lean declaration |
| --- | --- |
| Lemma 1, stack decoder identity | `read_encode` |
| Lemma 1, code length | `encode_length` |
| Lemma 1, actual covering family | `expression_is_encoded` |
| Lemma 1, number of codes | `code_card` |
| Theorem 2, exponential moment | `moment_identity` |
| Theorem 2, finite bad-word bound | `bad_count_bound` |
| Theorem 2, obstruction certificate | `finite_obstruction` |
| Theorem 3, expression-class obstruction | `binet_obstruction` |
| Lemma 4, positive logarithmic margin | `momentGap_pos` |
| Lemma 4, negligible explicit entropy | `prefix_entropy_eventually_lt` |
| Theorem 5, logarithm-to-power step | `power_certificate_of_entropy` |
| Theorem 5, asymptotic obstruction | `asymptotic_third_obstruction` |

The pair-cardinality identity and eventual finite certificate are proved as supporting lemmas. The graph-to-expression transfer and matching one-third lower guarantee are cited published results, not re-formalized DAG theorems. The final Lean obstruction applies to the larger actual expression class.

## Remaining work

The original question also asks for improved approximation algorithms. This result does not rule out a better approximation ratio relative to the optimum. Efficient explicit near-extremal constructions and exact finite-size extremal values remain open. Novelty is provisional: targeted literature searches found no earlier statement of this thin-input conclusion; no specialist review is claimed.

The-Anh Vu-Le directed the research. OpenAI Codex generated the argument and artifacts, with cross-agent source review. Apache-2.0; see `LICENSE`.
