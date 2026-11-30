# Selection, repository audit and literature comparison

## Original question

Catalogue entry `fan2022.1` asks for the smallest growth rate of `k_m` for
consistent inference from **whole-sequence k-mer counts without block methods**.
It specifically asks whether `k_m/m` can tend to zero while the two-tree total
variation distance tends to one. The exact source row is preserved in
`audit/source-question.json`.

The mathematical claim here is that every diverging `k_m` works in the original
stationary CFN setting, and that divergence is necessary for universal
consistency by the source's fixed-k theorem. Root location is asserted only for
ultrametric trees; ordinary stationary reversible data identify an unrooted
metric. A two-tree TV conclusion requires different identifiable pairwise
correlation matrices.

## Repository search before selection

The audit started from main commit
`0960bcc7ac47dc7e28b8be676aaefecac5665507`. It examined all 105 entries in the
requested family, including 95 theoretical entries; the main directory tree;
the bodies of all 286 then-available pull requests, open and closed; and the
branch-name inventory. Searches used question identifiers, author/source names,
and theorem descriptions. Final targeted PR searches for each selected question
returned no prior match. The source/index record and hashes of reviewed PR
bodies are in `audit/repository-snapshot.json`.

Previously approached questions were excluded, including:

| Question | Existing work | Decision |
| --- | --- | --- |
| `janson2004.3` | [PR #9](https://github.com/vltanh/phylogenetics-open-questions/pull/9), common-support recursion and blocking certificates | Excluded |
| `janson2004.2` | [PR #32](https://github.com/vltanh/phylogenetics-open-questions/pull/32), quadratic erasure contraction | Excluded |
| `davidson2020.1` | [PR #61](https://github.com/vltanh/phylogenetics-open-questions/pull/61), agglomeration counts | Excluded |
| `dasarathy2014.3` | Overlap with [PR #179](https://github.com/vltanh/phylogenetics-open-questions/pull/179), `metal.1` random-rate work | Excluded |

The similarly named Fan 2020 indel/length problem is a different source and
observation model. It was not treated as permission to repeat an earlier result.
No prior approach to this growing-k question was found in the audited repository.
This is a dated search finding, not a guarantee about all later branches or
uncatalogued work.

## Primary literature reviewed

| Source | Relevant result and distinction |
| --- | --- |
| Fan, Legried and Roch, *An impossibility result for phylogeny reconstruction from k-mer counts*, AAP 32 (2022), 4893–4913, [DOI](https://doi.org/10.1214/22-AAP1805), [author manuscript](https://arxiv.org/pdf/2010.14460) | Theorem 1 supplies the fixed-k impossibility; Section 4 asks the growth-rate question. The lower-bound half is credited and reused, not claimed as new. |
| Allman, Rhodes and Sullivant, *Statistically consistent k-mer methods for phylogenetic tree reconstruction*, JCB 24 (2017), 153–171, [DOI](https://doi.org/10.1089/cmb.2015.0216), [author PDF](https://eallman.github.io/papers/kmer_paper.pdf) | Model parameters are identifiable from distributions/moments of word counts; positional blocks can estimate expectations. That observation scheme does not give the arbitrary-divergence whole-spectrum result. |
| Motahari, Bresler and Tse, *Information theory of DNA shotgun sequencing*, IEEE TIT 59 (2013), 6273–6289, [primary manuscript](https://arxiv.org/abs/1203.6233) | Classical sequence assembly and repeat thresholds. Logarithmic-length reconstruction is not the claimed novelty; the present method extracts an endpoint and averages lag fluctuations without assembling a sequence. |
| Dehnert, Plaumann, Helm and Hütt, *Genome phylogeny based on short-range correlations in DNA sequences*, JCB 12 (2005), 545–553, [DOI](https://doi.org/10.1089/cmb.2005.12.545), [PubMed record](https://pubmed.ncbi.nlm.nih.gov/15952877/) | Earlier empirical use of within-sequence correlations is credited. The new claim is the count-only CFN statistic, its rigorous finite covariance analysis and sharp growing-k criterion. |

The current [Roch research page](https://people.math.wisc.edu/~roch/research.html)
was also checked for related follow-up work. Targeted searches used both search
engines, including the stronger engine for recall and the final update.
Query families included:

- `Fan Legried Roch k-mer growing k consistent reconstruction`;
- `whole sequence k-mer counts growing word length phylogeny consistency`;
- `k-mer autocorrelation phylogenetic consistency lag correlations`;
- `minimum growth k_m k-mer total variation reconstruction`;
- `within sequence correlation phylogeny consistency stationary CFN`.

No published proof of the arbitrary-divergence criterion was located. Searches
cannot establish priority, so the result is marked **Claimed**, not presented
as a peer-reviewed resolution. Every materially used older result is identified
in the paper and submission metadata.

## Selection and work ledger

The first parallel tracks targeted the older 1999–2001 questions: sparse maximum
compatibility, information subadditivity, and the branching-number extension.
The latter could settle two channel families with one explicit counterexample;
the compatibility track offered a practical certifier and a matching sample
order. This newer question was pursued after a tractable endpoint/lag route
emerged, because it appeared capable of settling the entire requested growth
class rather than one logarithmic regime.

For this question the following weaker approaches were superseded:

1. **Repeat-free assembly at logarithmic k.** Useful background, but it does not
   settle the authors' minimum-growth question. The final estimator does not
   need unique assembly.
2. **One lag or one count moment.** Its normalized fluctuation does not vanish
   for fixed k. Averaging an unbounded number of lags controls this issue.
3. **Ignoring the sequence endpoints.** This can create large bias when k is
   comparable to m. The final spectrum-flow correction works for all `k ≤ m`.
4. **Conditioning the moment calculation on endpoint success.** This would
   destroy iid sampling. The proof uses an unconditional ideal-statistic bound
   followed by an event union.
5. **Assuming covariance or decoder properties in Lean.** Rejected. The final
   draft constructs the product law, proves the moments, classifies the four
   edges, defines the decoder and derives its probability bound and convergence.

## Remaining work

Independent human review and actual Lean/Comparator checking remain pending.
Mathematically, noisy or canonicalized spectra, indels, nonstationarity,
confidence-optimal constants and growing-taxon regimes remain outside the
original fixed-tree resolution. No broader claim about these models is made.
