# Selection and research ledger

**Status:** **Claimed (solved)** for `quintet-rooting.1` and its duplicate `qr-star.1`.

## Why this question

`quintet-rooting.1` is the 2022 conjecture that the original QR method is statistically consistent under the MSC, even on five leaves. The 2023 `qr-star.1` row asks the converse question after identifying an informal failure mechanism. Treating these as two research projects would duplicate one problem, so this is one package and one PR.

The repository main branch was checked at `0960bcc7ac47dc7e28b8be676aaefecac5665507`. Main contained no QR/rooting-cost package. Recent PR metadata was checked by the coordinating agent and revealed no existing `quintet-rooting` or `qr-star` result. The nearby `allman2018-star.1` quintet metric inversion/root-sign result (PR #88) was excluded.

The task's other parallel targets concern a 2011 sample-complexity question and duplication–loss rooting; they do not duplicate this score theorem.

## Source audit

- Tabatabaee, Sarker and Warnow (2022), [DOI 10.1093/bioinformatics/btac224](https://doi.org/10.1093/bioinformatics/btac224), defines the published cost using unordered invariant pairs and conjectures consistency.
- Tabatabaee, Roch and Warnow (2023), [DOI 10.1089/cmb.2023.0185](https://doi.org/10.1089/cmb.2023.0185), §2.4, explicitly labels the score-tie argument informal and conjectures inconsistency. The author-hosted journal PDF was read from [QR-STAR-paper/JCB-paper.pdf](https://github.com/ytabatabaee/QR-STAR-paper/blob/main/JCB-paper.pdf).
- Allman, Degnan and Rhodes (2011), [DOI 10.1007/s00285-010-0355-7](https://doi.org/10.1007/s00285-010-0355-7), Appendix B, supplies the explicit balanced-quintet probabilities and the topology numbering.
- The source audit of [ytabatabaee/QR-STAR](https://github.com/ytabatabaee/QR-STAR/tree/0ff7b4013344a553f9ee433697a96bbf04776f05) at commit `0ff7b4013344a553f9ee433697a96bbf04776f05` found ordered invariant pairs and upper-class inequality denominators in `fitness_cost.py`. The formal theorem targets the published score; the inspected implementation has the same local comparison with invariant weight two because its surviving inequality classes have equal sizes. Both conventions are independently checked.

Searches for a later rigorous QR inconsistency theorem returned the original QR/QR-STAR studies and related material. This is a scoped novelty check, not a claim that all possible literature has been exhausted.

## Established

1. Exact empirical score differences for both relevant wrong roots, with arbitrary invariant weight.
2. A necessary and sufficient local strict-error cone for the published weight-one score.
3. The cone still forces an error for every weight at least one.
4. Strict probability gaps and positivity for every finite positive balanced MSC parameter triple.
5. An actual finite product-law lower bound `q/3−4/(mγ²)` on a strict wrong-root event.
6. A positive eventual lower bound, so the strict-error probability does not converge to zero.
7. Exact Kingman-history agreement with the input probability formulas, plus all seven-root cost checks.

## Strengthening retained separately

The exact multinomial covariance and the local cone yield a hand-derived Gaussian limit formula. It is recorded in `docs/asymptotic-notes.md`, with a proposed universal lower limit of 0.655525... and a positive-parameter family with error tending to one. The CLT and solid-angle integration were not formalized, so this note is deliberately outside the formal paper. Its algebraic parameter ratio is included among the independent Lean targets.

## Stopped or unclaimed extensions

- A limiting population-score tie was rejected as an insufficient proof of inconsistency.
- The elementary finite probability proof replaced the CLT as the basis of the main theorem.
- The other four roots need not be fully analyzed to prove inconsistency: one strictly cheaper wrong root already excludes the truth from every minimizer.
- Larger-taxon aggregation, a full consistency classification for the two other rooted shapes, and a new improved estimator remain open here. They are not required to resolve the original universal consistency conjecture.

## Review boundary

All numbered paper results have matching source-level Lean statements and proofs. The published continuous-time MSC probability formula and finite root-to-class table are the model/interpretation inputs. No compilation, kernel verification, Comparator/NanoDa execution, or external Palomar registration has been performed.
