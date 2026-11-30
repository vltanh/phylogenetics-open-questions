# Source and novelty audit

Checked November 29, 2026. This records what was actually established, not a guarantee of novelty.

| Source | Relevance | Distinction / use |
|---|---|---|
| [Vera-Ruiz et al. 2014](https://doi.org/10.1186/1471-2105-15-S2-S8) | The introduction explicitly proposes generalization from nucleotides to amino acids. The tests section gives a Markov-chain chi-square test and a fitted reversible likelihood-ratio test. | Exact conditional finite-pair test follows the same row-sum null and works for all finite alphabets. We do not claim improved power over their likelihood-ratio test. |
| [Vera-Ruiz, Robinson and Jermiin 2022](https://doi.org/10.1093/sysbio/syab074) | Broadens evolutionary conditions, with DNA recoding the stated subject. | Does not establish the present rank-one all-partition classification or the positive-reversible binary-selection reduction. |
| [Jernigan and Baran 2003](https://doi.org/10.1016/S0167-7152(03)00126-3) | General Markov-chain lumpability test; corrected degrees of freedom `(m−1)(n−m)`. | This formula and the row-sum criterion are prior work, not new theorems claimed here. |
| [Hemerik and Goeman 2018](https://doi.org/10.1007/s11749-017-0571-1) | Exact randomization and random-permutation testing. | General randomization principle is prior work. This package proves its concrete finite recoding formulation and does not supply the Monte Carlo extension. |
| [Derisavi, Hermanns and Sanders 2003](https://doi.org/10.1016/S0020-0190(03)00343-0) | Efficient optimal lumpable refinement with prescribed initial distinctions. | Choosing an arbitrary binary partition is a different problem; the positive symmetric reduction does not contradict refinement algorithms. |
| [Grimmett and Holmes 2026](https://doi.org/10.1007/s10959-026-01500-w) | Strong lumpability criterion and coalescing block measures. | Used as background; not a source for the selection hardness. |
| [D'Angeli and Rodaro 2026](https://arxiv.org/abs/2607.17335) | Relates graph congruences and Markov lumpability; NP-completeness for Eulerian lumpable quotients. | Our model restriction is a prescribed binary quotient of a positive symmetric rational generator arbitrarily close to equal input. No claim of first hardness for all aggregation variants. |

Searches included exact terms for lumpability, NP-completeness, binary/two-block partitions,
rank-one matrices, reversible generators, and SUBSET SUM. The repository PR audit contained no
`veraruiz2014` directory or title; existing PoMo Lie-algebra and other model-theory work was excluded.

## Classical dependencies not claimed as new

The semantics of the row-sum criterion, the CTMC semigroup interpretation, the law of total
probability, and the NP-completeness of SUBSET SUM are background. The finite statements that
carry the new algebraic claim are independently proved in the manuscript and represented by the
same definitions in Lean. The conditional exact test is a proved application of existing statistics.

## Remaining work

- Compile the source draft and run the Comparator and axiom audit.
- Independent human review and a broader specialist novelty check.
- Evaluate power and scalable exact/calibrated Monte Carlo implementation for real amino-acid data.
- Handle inferential validity when recoding groups are chosen on the same observed data.
