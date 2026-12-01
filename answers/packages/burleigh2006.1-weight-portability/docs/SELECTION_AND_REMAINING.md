# Selection, prior work and remaining questions

## Chosen catalogue question

**`burleigh2006.1`**, Burleigh, Driskell and Sanderson (2006), Discussion p. 437:

> Weight input trees unequally in supertree analyses, for example by gene length or by the number of variable characters, instead of treating every gene as a single character.

This is the repository's question text, not a quotation from the article. Source: [Systematic Biology 55, 426–440](https://doi.org/10.1080/10635150500541722). The original discussion was read before selecting the model-specific theoretical subproblem.

The project screens the current 213-PR index against exact question identifiers and PR bodies. No existing body matched `burleigh2006.1` at selection. Related completed work is not treated as an untouched field. No global catalogue status was changed.

## Proposed contribution

The precise claim is a characterization of fixed **nonnegative** gene weights that preserve actual likelihood maximizing sets under a quartet MSC composed with a known symmetric gene-error channel, simultaneously for every finite repeated-class panel and every branch signal in any nonempty open interval. The characterization, interval-strengthened impossibility, exact three-gene witnesses, replication formulas and finite mean-score identity are proved in the draft.

The result is local and model-specific. It partially addresses the original weighting proposal by showing exactly when one gene-only scalar can remain likelihood-optimal across branches. It also supplies the known branch-specific weighting formula for a practical reference implementation. It does not claim to invent weighting or settle global supertree inference.

## Closest prior work and explicit exclusions

| Prior work | What was already known | Distinction of this package |
|---|---|---|
| [Nitzan–Paroush 1982](https://doi.org/10.2307/2526438); [Grofman–Owen–Feld 1983](https://doi.org/10.1007/BF00125672) | Optimal weighted binary voting uses log odds. | The log-weight formula is background. |
| [Karotkin–Paroush 1994](https://doi.org/10.1016/0167-2681(94)90006-X), J. Econ. Behav. Organ. 23, 343–354 | A shared attenuation model `p_i(t)=t c_i+(1-t)/2` changes optimal binary fixed-committee rules within an essential order. | Noise-induced decision changes themselves are prior. Our theorem is an exact ternary MSC all-count interval iff, with all ties and arbitrary repeated panels; the returning 0→1→0 example exposes a further ternary behavior. |
| [Qing et al. 2014](https://aclanthology.org/C14-1145/), §2.3 | Symmetric multiclass likelihood weighting uses `log((m−1)p/(1−p))`. | For `m=3`, substitution of the MSC/error probability gives exactly our background weight formula. |
| [Zhang–Mirarab 2022, wASTRAL](https://doi.org/10.1093/molbev/msac215) | Practical weighted quartet inference using gene uncertainty and branch information, with theoretical guarantees under stated models. | We do not replace its algorithm or refute consistency; we classify universal exact portability under a different explicit channel. |
| [Rabiee–Mirarab 2022, QuCo](https://doi.org/10.1093/bioinformatics/btac265) | Marginalized quartet likelihoods and co-estimation. | Marginalization is background; the observation bridge is proved to make our portability statement literal. |
| Prior `sayyari2016.3` package | Information and computational limits when scalar gene support omits alternative probabilities. | Here the full symmetric error channel is known. The issue is reuse across branch signals with differing observed calls. |

The 2025 ECSQARU paper [Bauer–Karge, Elicit and Weigh](https://iccl.inf.tu-dresden.de/w/images/d/d1/ECSQARU_paper.pdf) points directly to Qing et al.'s earlier multiclass formula. It was checked as a novelty lead; the manuscript cites the primary 2014 source. We found no prior statement of the exact all-count interval characterization, but this search is not proof of priority. External specialist review remains necessary.

## Stopped route: `sayyari2016.2`

The initial task was to estimate required gene counts from an estimated ILS level. The [2016 source](https://doi.org/10.1093/molbev/msw079) explicitly proposes this. We stopped before constructing a formal package because ordinary concentration/planning and sequential multinomial selection would overlap existing work:

- [Shekhar, Roch and Mirarab 2018](https://arxiv.org/abs/1704.06831): ASTRAL sample complexity, including short-branch scaling.
- [Chan, Li and Scornavacca 2022](https://doi.org/10.1007/s00285-022-01786-4): exact large-sample quartet error exponents and improved sample-complexity bounds.
- Classical sequential multinomial selection: [Biometrika 66 (1979), 171](https://academic.oup.com/biomet/article-abstract/66/1/171/223862) and the Bechhofer/Kiefer/Sobel line of work.
- Existing repository PRs #55 (least-favourable-star topology tests), #182 (bipartition-cover sample bounds), #146 (root-quintet minimax), and #131 (sequential evidence in CFN) were excluded from rediscovery.

What remained unresolved on that route was an author-specific, genuinely new finite planning result with estimated rather than known ILS. No claim of solving `sayyari2016.2` is made; no separate question directory is created for this stopped attempt.

## Boundaries established

1. **Arbitrary repetitions matter.** Necessity is false for a single fixed finite panel; the two-locus exception is explicit.
2. **The channel is known.** Gene length, bootstrap support and fidelity are not equated.
3. **Signal is supplied.** We do not jointly optimize or integrate over branch length.
4. **Conditional optimality differs from consistency.** Positive fixed weights still have the correct population score preference. Rare repeated witnesses do not establish typical-data failure.
5. **Quartets are local.** Compatibility of optimal local decisions and global species-tree topology are unaddressed.
6. **Formal draft differs from kernel verification.** The complete proof scripts remain uncompiled as requested.

## Remaining work

High-value continuations include characterizing exactly portable weights for one fixed class-count vector; asymmetric calibrated error channels; joint estimation of signal and fidelity; uncertainty in the supplied signal; and compatibility-preserving global use of branch-dependent weights. The current proof makes no unsupported claim that these extensions follow automatically.

The next package stage is pinned Lean elaboration, kernel/axiom/Comparator checks, independent specialist priority review and maintainer submission decisions. The present workflow does not contact authors or submit to Palomar.
