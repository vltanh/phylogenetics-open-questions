# Research and priority audit

**Question:** `allman2011-mixtures.1`

**Audit date:** 29 November 2026

**Repository baseline:** `0960bcc7ac47dc7e28b8be676aaefecac5665507`

**Outcome:** Partial; exact six-preimage witness and regular-stratum inverse/bound.

## Original question

The [catalogue row](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv) asks:

> Can exactly 6, 10 or 12 biologically relevant (stochastic) parameter choices produce the same distribution in the 4-taxon two-class JC mixture on a single tree topology, whose parameterization is generically 12-to-1?

It points to Example 26, Section 6, page 720 of [Allman, Petrović, Rhodes and Sullivant (2011)](https://doi.org/10.1109/TCBB.2010.79), [author manuscript arXiv:0909.1854](https://arxiv.org/abs/0909.1854).

Proposition* 25 is explicitly computational: it reports generic degree twelve using random-point calculations. Example 26 already gives stochastic counts two, four and eight. Our work does not present those examples, the degree-twelve claim, or the standard Fourier parametrization as new results. Proposition 6 specifies the biological Fourier factors `(0,1]`, which is the domain used here.

## Repository search before development

The audit searched the catalogue, existing directories, all fetched branch history, and all-state pull requests. The exact-ID query for `allman2011-mixtures.1` returned no PR. The companion exact-ID queries for `.2`, `.5`, `.6` and `.7` also returned no PR. A broader `allman2011-mixtures` query found [PR #153](https://github.com/vltanh/phylogenetics-open-questions/pull/153), concerning `.4` and equal-input contraction, which was excluded from candidate work.

The coordinator also searched all fetched history with `git log --all -G` over Markdown and TeX sources. No earlier attempt at `.1` was located. Searches included problem-ID references as well as the JC stochastic-fibre wording, not just directory names. The reference `fischer2025-perfect.3-fixing-taxon-extremum` was used for packaging, not as a source of mathematical claims or verification status.

These are bounded repository searches. They cannot exclude an undocumented private attempt or a reference that uses different terminology.

## Literature search and what it settles

Primary sources inspected:

1. **Allman et al. (2011), original article and Example 26.** Establishes the question and known 2/4/8 examples. The `[0,1]` mixing-weight endpoints cannot affect our regular fibres because the minor factorization forces `Delta=0` at either endpoint.
2. **[Author supplementary materials](https://sethsullivant.wordpress.ncsu.edu/twotrees/).** Provides the Singular calculations, the already known stochastic examples and the random-point evidence. Its distinct-quartet K2P/K3P calculations were reported as not finishing after weeks, motivating a smaller algebraic inverse problem first.
3. **Baños et al., [Dimensions of group-based phylogenetic mixtures](https://doi.org/10.1007/s11538-018-0489-0) (2019).** Concerns dimensions and does not supply a stochastic-fibre count or this inverse.
4. **Bryson Kagy and Seth Sullivant, [Identifiability of Large Phylogenetic Mixtures for Many Phylogenetic Model Structures](https://doi.org/10.1007/s11538-026-01782-5) (2026), [open full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC13694390/).** The structural and leaf-count hypotheses of its large-mixture identifiability results do not settle this same-topology, four-taxon fibre question.

Search phrases included `Jukes Cantor mixture six stochastic preimages`, `Jukes Cantor mixture twelve-to-one`, `JC quartet mixture quartic inverse`, and the original paper title combined with `Example 26`, `six`, and `parameter identifiability`. The original paper, author supplement and later identifiability work were followed through their references. No published exact-six example or result excluding regular ten/twelve stochastic fibres was located. This is a documented novelty search, not proof of historical priority.

## Why this question was tackled first

The question dates to 2011 and has a concrete finite inverse problem. A rank-two `3×3` observable matrix permits a one-dimensional parametrization of each left cherry, avoiding an eleven-variable elimination. The resulting quartic gives an implementable exact enumerator, a class-wide stochastic bound, and an exact missing example. These outcomes have greater immediate throughput than reproducing expensive K2P/K3P elimination experiments.

The distinct-quartet questions `.5` and `.6` were screened but not developed into repository results. No draft claim about those questions is included.

## Established and parked

**Established in the draft:** the complete observable table, denominator-checked inverse in both directions, root-pair injectivity, a bound of eight on the stated regular stratum, and a complete exact six-preimage example. The published eight-preimage example lies in this stratum, so the bound is attained.

**Parked:** exceptional finite fibres with `Delta=0`, covariance `C=0`, or identically zero quartic. These include alternative coordinate charts and possible positive-dimensional fibres. Continuity from the regular bound would not justify their exclusion. Completing those strata, including zero-length edges, is the natural next step toward settling the remaining ten/twelve question. No theorem about them is claimed here.

The exact-six part answers one of the original alternatives outright. The whole catalogue question remains **Partial** because the exceptional ten/twelve possibilities have not been ruled out.
