# Primary sources, selection and novelty audit

Audit date: November 29, 2026 (user-facing date).
Repository baseline: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Original question

`thorne1992.2`, Statistical alignment, theoretical, 1992:
What are the effects of not obtaining maximum-likelihood estimates for all
parameters, using observed base frequencies and fixing the insertion rate by a
formula? Source: Thorne, Kishino and Felsenstein, *Inching toward reality*,
Section 4.1, p. 10; DOI https://doi.org/10.1007/BF00163848.

The source's Eq. (12) is an independent-sequence likelihood maximizer, not a
mean-matching formula for arbitrary fragment continuation. At `r=0` it reduces
to `rho=(s_A+s_B)/(s_A+s_B+2)`. The source explicitly says the effects of not
jointly maximizing are unknown. An author-associated copy was inspected at
https://www.academia.edu/18169705/Inching_toward_reality_An_improved_likelihood_model_of_sequence_evolution
alongside the DOI/primary bibliographic record. Equations (3), (4), (10)–(12)
and Section 4.1 establish the model and original parameter rule.

## Repository exclusion audit

The coordinating agent audited all 286 open/closed PRs and all reachable Git
history, and compared all 236 theoretical Statistical alignment rows. A second
historical text search inspected 4,992 relevant text blobs to detect screened
or parked attempts without question-named directories. No earlier attempt on
`thorne1992.2` was found. Targeted all-state GitHub PR searches for
`thorne1992` and `thorne1991.5` also returned no matching PR.

The old-problem candidate audit excluded:

- `thorne1991.2`: PR 158, finite-feature convergence.
- `allison1994.3`: PR 53, posterior-mask barrier.
- `thorne1991.5`: previously screened in repository research notes, despite no
  question-named PR; excluded under the user's broader previous-work rule.
- Broad early requests for long indels, multiple statistical alignment and
  evolutionary-rate heterogeneity: substantial subsequent literature already
  supplies models or algorithms. They are not presented here as untouched
  breakthroughs.

Selection prioritized a concrete 1992 inference question with an exact
all-length characterization and a finite-likelihood correction. An elementary
independent-length MLE calculation was rejected as insufficiently faithful to
the source's related-sequence likelihood.

## What is already known

| Source | Established material used here |
| --- | --- |
| Thorne, Kishino and Felsenstein (1991), https://doi.org/10.1007/BF02193625; primary PDF https://pages.stat.wisc.edu/~larget/phylogeny/Thorne-Kishino-Felsenstein-JME-1991.pdf | TKF91 CTMC, stationary geometric lengths, lineage probabilities and statistical-alignment likelihood. |
| Thorne, Kishino and Felsenstein (1992), https://doi.org/10.1007/BF00163848 | Fragment extension, F84 substitution structure, marginal ratio rule and the question about joint fitting. |
| Hein et al. (2000), https://doi.org/10.1006/jmbi.2000.4061; primary PDF https://web.math.ku.dk/~wiuf/journalWiuf/jMolBiol302.pdf | Simplified one-state likelihood recursion and numerical parameter inference. The published globin result reports a fitted mean length close to the average, not a general proof of equality. |
| Lunter, Drummond, Miklós and Hein (2005), https://www.cs.auckland.ac.nz/~alexei/2005_Lunter_etal_bookchapter.pdf | Section 1.2.3, Eqs. (1.11)–(1.12), recommends fixing the rate ratio from average sequence length and motivates this by a single geometric marginal. Section 1.2.4 reviews the one-state recurrence and warns about negative terms. |
| Holmes (2005), https://doi.org/10.1093/bioinformatics/bti177; https://pmc.ncbi.nlm.nih.gov/articles/PMC7197704/ | Evolutionary EM for ML insertion/deletion-rate estimation, including unaligned-sequence use. General EM, rate scores and rate fitting are not new contributions here. |
| Large and Holmes (2026), *Variational inference in coupled models of amino acid substitution*, preprint v2, August 4, https://doi.org/10.64898/2026.05.16.725674; https://pmc.ncbi.nlm.nih.gov/articles/PMC13228302/ | Current primary full text reviews CTMC EM and introduces covariant TKF92 indels in Section 6. The reviewed material did not state the all-length scaling/profile identity below. The initial search index returned a mismatched older title; the actual primary-page title/version is used. Its extensive supplementary materials have not been exhaustively ruled out. |

The TKF91 signed recurrence, expected-length heuristic, CTMC parameterization,
logarithmic mean inequality and general calculus facts are credited background.
The one-row lineage formula is a model-specific explicit rederivation, not a
new evolutionary process.

## Proposed contribution and limits

The main proposed result is the exact joint-likelihood scaling curve and its
necessary ratio condition at every interior local maximum, uniformly over
all input words. The complementary proposed result is the exact conditional
score identity at that ratio, which isolates precisely the contribution that
vanishes when the substitution-mixture parameter is allowed to compensate.

Searches included combinations of TKF91/TKF92 with maximum likelihood, mean
length, average length, stationary point, ratio, profile likelihood, base
frequencies and parameter estimation; both search engines and the primary
papers above were consulted. No matching general theorem was found in this
review. This is a documented targeted search, not exhaustive proof of novelty.

No new claim is made about general TKF92, arbitrary fixed amino-acid matrices,
statistical consistency, confidence calibration or optimality of empirical
composition. The original question is marked Partial, and literature-based
answers are distinguished from this draft's narrower contribution.
