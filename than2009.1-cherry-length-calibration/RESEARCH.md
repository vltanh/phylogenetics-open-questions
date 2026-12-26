# Selection, prior art, and checkpoint

## Selection

The 2009 question `than2009.1` asks to use per-branch extra-lineage summaries for divergence-time or population-size inference. It had no package in main or in the screened PR descriptions through #104 at selection. Existing PR #47 addresses branch-length identifiability from the **full collection of clade probabilities**, which is different from this deliberately reduced single-cherry statistic.

The initial target `degnan2009.1` was excluded immediately: Wang and Degnan (2011), *Performance of Matrix Representation with Parsimony for Inferring Species from Gene Trees*, already proves that full MRP can be inconsistent under the MSC and that triplet MRP is consistent. Source: https://www.degruyterbrill.com/journal/key/sagmb/10/1/html . No duplicate MRP package was created.

## Primary sources and attribution

1. Than and Nakhleh (2009), https://doi.org/10.1371/journal.pcbi.1000501 , Results/Discussion, Analysis of the Apicomplexan Data Set. The motivating suggestion uses per-branch counts for time/population analysis. Minimum reconciliation counts do not equal realized coalescent-survival counts.
2. Zhu, Degnan and Steel (2011), https://doi.org/10.1016/j.tpb.2011.03.002 . Classical neutral-coalescent clade probabilities; the pair-clade root value is established background.
3. Mehta, Bryant and Rosenberg (2016), https://rosenberglab.stanford.edu/papers/MehtaEtAl2016-PNAS.pdf . Exact monophyly calculations on arbitrary species trees; no first general algorithm is claimed here.
4. Mehta, Steel and Rosenberg (2022), https://doi.org/10.1089/cmb.2021.0647 ; manuscript https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/rohan.pdf . Equations 30–32 give the known conditional upper bound 1/3. The new package credits that half of the envelope explicitly.
5. Clopper and Pearson (1934), https://doi.org/10.1093/biomet/26.4.404 . Classical exact binomial coverage; only the deterministic transformation into branch-length information is a new formal target.

Searches checked MRP consistency, extra-lineage identifiability/calibration, monophyly bounds and the arbitrary-tree monophyly papers. No matching sharp finite-n calibration interval was found. This is a focused literature screen, not exhaustive priority certification.

## Established here

- The potential uses total outsiders, not just those already sharing the focal population. This fixes the possible staged-arrival gap in an informal all-lineages-at-root argument.
- Its exact drift is `(m-k)(3m-k+1)/(3m(m+1))`.
- The finite first-event model has exact range `[2/(3(m+1)),1/3]`.
- Cherry survival, log-length and supplied-mean confidence intervals follow exactly.
- The staggered star gives every point of the sharp closure with `z=exp(-3*tau)`.
- Two positive balanced quartets have identical distributions for every ordered sample of the selected cherry score, but different focal lengths.

## Remaining work

The full original question remains open here. Joint identifiability from all branch-score means may differ sharply from the single-cherry obstruction. For a binary gene tree and a species cluster C,

`XL_C = |C|-1 - sum_{A subset C, |A|>=2} 1[A is a gene clade]`.

This gives a concrete reduced-moment map to investigate. On the balanced quartet, with `X=exp(-x)`, `Y=exp(-y)`, the two means are `2X/3+XY/9` and `2Y/3+XY/9`; jointly this map is injective. On the rooted caterpillar, the means are `X(2/3+Y^3/9)` and `Y(2/3+X/3)+XY^3/6`. These observations are checkpoints, not claims formalized by this package.

A stronger conditional bound can retain current outsider count k as well as total m: the candidate interval is `[v(m),v(k)]`. The upper potential is harmonic under local pair competition, unaffected by remote outsider mergers, and decreases at an arrival. An explicit two-index continuation model and its semantic proof remain to be written.

The raw labelled genealogy probability-space construction, arbitrary time-varying populations, general non-cherry branches, multi-individual sampling, estimated gene trees and interlocus dependence remain outside the current formal scope. The source draft must be compiled and audited before claiming machine verification.
