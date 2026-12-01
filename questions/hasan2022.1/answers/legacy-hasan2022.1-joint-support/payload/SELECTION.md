# Selection and prior-work audit

Audit date: 29 November 2026 (America/Chicago).
Repository base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Repository exclusion

The exact `hasan2022.1` query returned no all-state pull requests. An all-ref path
history search found no matching directory or prior work on this ID. The audit
included cloned remote branches, not just main. Existing placement work on
`pplacer.1` (#7, #76), `matsen2013-closest-leaf.3` (#7, #71), and `misa.7` (#165)
was excluded. No existing question package was modified or republished.

Reproducible commands:

```sh
git log --all --format= --name-only -- '*hasan2022*'
git log --all --format= --name-only -- '*matsen2013*'
```

The GitHub all-state PR search used the literal string `"hasan2022.1"`; the result
was empty at the selection audit. This is a dated observation, not a claim that
parallel work can never subsequently appear.

## Earlier candidate screened out

`matsen2013-closest-leaf.5` (2013) asks how many representative leaves to choose.
PARNAS (2023), DOI 10.1093/sysbio/syad028, already gives represented-diversity curves,
selection of a count meeting a requested diversity percentage, and minimum count
for full radius coverage. Thus natural operational versions have literature
answers, although the broad choice of a biologically desirable objective remains
application dependent. This was not repackaged as new research.

A proposed penalty-path/nonconvexity route was also screened out: prior facility
location work already observes nonconvex p-median cost versus facility count even
on trees (author manuscript https://www.math.tau.ac.il/~atamir/wor_02.pdf).

## Chosen source

Hasan, Balaban, Biswas, Bayzid and Mirarab (2022), *Distance-Based Phylogenetic
Placement with Statistical Support*, Biology 11:1212,
https://doi.org/10.3390/biology11081212 . Section 4 explicitly proposes joint query
distance sampling and covariance approximated from a best placement. Section 2.1.2
states the independent binomial/Poisson approximation that motivates the question.
The draft implements the proposed joint-covariance mechanism under explicit models.
It does not claim to settle the paper's empirical support-accuracy question.

## Closest literature and exact boundary

| Source | Established contribution | Treatment here |
|---|---|---|
| Bulmer (1989), https://doi.org/10.1093/genetics/123.3.615 | JC shared-query covariance via the delta method | Credited, rederived finite-state special case; not new |
| Gil (2014), https://doi.org/10.7717/peerj.583 | Symmetric-model covariance and general Markov approximations | Credited; scalar covariance is not claimed as a new theorem |
| Susko (2003), discussed explicitly by Gil | General ML distance covariance from site-score products | Credited in the boundary discussion; no claim of first general covariance formula |
| Zwiernik (2017/2018), https://arxiv.org/abs/1708.00847 , §2.3 | Linear latent-tree moment framework encompassing discrete models | Credited; no claim of inventing the representation |
| Aliatimis, Yoshida, Boyacı, Grant (2026), https://doi.org/10.1186/s12859-026-06495-z ; https://arxiv.org/abs/2506.16425 | MSC/substitution covariance decomposition and Gaussian-sampled support for METAL | Gaussian distance resampling and total-covariance decomposition are not new |

The narrower contribution is a constructive, model-exact, tree-linear
factor-application algorithm for the whole query-score vector, with explicit
nonnegative innovation factors, arbitrary kernels and finite model classes,
query-state conditioning, and correct hierarchy of site/alignment uncertainty.
The sampling scale is independent of sequence length after model preprocessing.
No source found in the searches below gave this exact placement package; absence
from a search is not proof of priority.

Search families covered the original question title/ID, phylogenetic distance
covariance and shared-path JC formulas, general Markov covariance, Gaussian tree
sampling in linear time, rate mixtures, latent tree moment models, and newer
covariance-based phylogenetic support. Both available web search engines were
used; primary papers and author manuscripts were preferred. The 2026 METAL paper
was specifically checked because it directly overlaps the Gaussian-support idea.

## Scope decisions

The initial JC-only covariance idea was abandoned as already classical. Generic
Gaussian sampling is also prior art. The result was broadened to an actual finite
Markov-source induction, arbitrary real site scores and supplied class-specific
trees. It is labelled Partial because model fitting and empirical calibration
are necessary to finish the original practical direction. No experimental claim
is inferred from covariance algebra or tiny enumerations.
