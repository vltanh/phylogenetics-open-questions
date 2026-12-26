# Posterior expected-match scoring in PRIME

Yamada, Gotoh and Yamana ask whether alternative objectives or pairwise alignment information can improve PRIME. Their follow-up study implements maximal expected accuracy (MEA) in its group-to-group alignment and compares it with PRIME's weighted substitution and piecewise gap scoring. [Yamada, Gotoh and Yamana (2006), Discussions and Conclusion, p. 14](https://doi.org/10.1186/1471-2105-7-524) [Yamada, Gotoh and Yamana (2008), Sections 2.1.1 and 2.3](https://doi.org/10.2197/ipsjtbio.1.2)

For each pair of sequences across the profiles, standard forward and backward algorithms on a match, insertion and deletion pair HMM give residue-pair posterior probabilities. For fixed profiles, the expected number of correct cross-profile pairs in a proposed merge is the sum of the probabilities for the pairs it aligns. Pairwise additivity follows from linearity of expectation. A diagonal move adds the sum of posterior probabilities of pairs across the merged columns, counting only residues. A gap move adds zero. This is the recurrence in Eq. (1). Section 2.1.1 describes weighted-SP acceptance in the general refinement loop. Section 2.3 describes the alternative solver used to propose group-to-group merges. [Yamada, Gotoh and Yamana (2008), pp. 3 and 6](https://www.jstage.jst.go.jp/article/ipsjtbio/1/0/1_0_2/_pdf/-char/en#page=5)

## Benchmark comparisons

| Reported mean | Piecewise PRIME | MEA initialization, piecewise refinement | MEA at both stages |
| --- | ---: | ---: | ---: |
| BAliBASE 3.0 reference SP | 0.858 | 0.865 | 0.839 |
| BAliBASE 3.0 column score | 0.568 | 0.574 | 0.532 |
| PREFAB 4 main set | 0.719 | 0.724 | 0.694 |
| PREFAB 4 weighting set | 0.652 | 0.655 | 0.622 |
| PREFAB 4 long-gap set | 0.657 | 0.658 | 0.606 |

The paired Wilcoxon signed-rank comparisons of MEA initialization with piecewise refinement against piecewise PRIME give $p=1.3\times10^{-6}$ for BAliBASE reference SP, $p=0.10$ for its column score and $p=3.7\times10^{-6}$ for PREFAB main-set quality. The MEA-at-both-stages variant has lower mean scores than the piecewise baseline in these comparisons and better Friedman rank sums. For example, the BAliBASE SP rank sums are 1061 for MEA at both stages and 1354 for piecewise PRIME, where lower is better. [Yamada, Gotoh and Yamana (2008), Sections 3.2–3.3 and Tables 2–4](https://www.jstage.jst.go.jp/article/ipsjtbio/1/0/1_0_2/_pdf/-char/en#page=7)

Section 3.1 describes `PRIMEafn,mea` as using affine refinement, while Table 1 names piecewise refinement for the same variant. The comparisons above use the baseline and MEA variants whose descriptions agree in the two locations. [Yamada, Gotoh and Yamana (2008), Section 3.1 and Table 1](https://www.jstage.jst.go.jp/article/ipsjtbio/1/0/1_0_2/_pdf/-char/en#page=5)
