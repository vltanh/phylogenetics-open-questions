# Research audit — ganesh2019.3

**Question status:** Partial. **Scoped theorem status:** Claimed.
Audit date: November 29, 2026. Searches were targeted; exhaustive historical priority is not certified.

## Original question and model

Ganesh and Zhang, *Optimal sequence length requirements for phylogenetic tree reconstruction with indels*, STOC 2019, pp. 721–732, DOI [10.1145/3313276.3316345](https://doi.org/10.1145/3313276.3316345). The accessible [full version, arXiv:1811.01121v3](https://arxiv.org/pdf/1811.01121), Section 5, specifically proposes infinite bitstrings observed only through their first `k(n)` bits, potentially removing the depth and insertion/deletion balance assumptions that prevent empty finite leaf strings.

The same paragraph expressly notes that finite sequence lengths were used to estimate block positions. Thus a simple truncation of the old algorithm is not an extension to the proposed observation model. Section 2 defines independent simultaneous substitutions, deletions and right insertions, and edge length

`λ = −log(1−2 p_sub) −log(1−p_del) + ½log(1+p_ins−p_del)`.

The finite-sequence theorem in Section 4 requires depth at most polylogarithmic and imbalance at most a constant times `log log n / depth`. The present construction has constant imbalance and therefore lies outside that theorem.

## Repository avoidance

Before developing the result:

- An all-state GitHub PR search scoped to `vltanh/phylogenetics-open-questions` for `ganesh2019 OR "infinite prefix" OR "infinite bitstrings"` returned no results.
- Main-branch tree path searches for Ganesh and prefix work returned no matching question directory.
- Prior PR [#207](https://github.com/vltanh/phylogenetics-open-questions/pull/207), on `daskalakis2013.1`, was excluded: it studies a finite-root arbitrary-height reconstruction checkpoint.
- Prior PR [#209](https://github.com/vltanh/phylogenetics-open-questions/pull/209), on `fan2020.1`, was excluded: it studies fixed-spectrum word-count obstructions. Here the observation retains every ordered bit in each prefix.
- Prior TKF parameter-identifiability and finite-channel moment-correction tracks were not reused.

These are repository-search observations, not claims that no unpublished concurrent work exists.

## Primary literature checked

1. **Ganesh–Zhang (2019)**, linked above. Source of the question, edge metric, threshold convention and finite-sequence guarantees. The infinite-prefix extension is explicitly left for future work.
2. **Daskalakis–Roch (2013)**, *Alignment-free phylogenetic reconstruction: sample complexity via a branching process analysis*, [DOI 10.1214/12-AAP852](https://doi.org/10.1214/12-AAP852). Earlier finite-sequence indel reconstruction and branching-process methods; not the present fixed-prefix insertion expansion obstruction.
3. **Andoni–Braverman–Hassidim (2010)**, *Phylogenetic reconstruction with insertions and deletions*, [author-hosted full version](https://www.mit.edu/~andoni/papers/phylo.pdf). Its discussed finite-sequence impossibility uses empty leaf strings. The present pure-insertion model has no extinction and all strings remain infinite.
4. **Holden–Pemantle–Peres (2018)**, *Subpolynomial trace reconstruction for random strings and arbitrary deletion probability*, referenced by Ganesh–Zhang as motivation for infinite strings. Its goal is reconstruction of a source string from traces, not identification of a growing labelled phylogeny from one ordered prefix per leaf. No new attribution claim about trace-reconstruction lower bounds is made here.

Search phrases included the source title and authors with `infinite`, `prefix`, `asymmetric`, `pure insertion`, `lower bound` and `phylogenetic reconstruction`. No exact prior statement of the proposed common-first-family lower bound was found. The elementary convex chord, moment iteration, union bound and two-experiment testing steps are standard and are credited as tools, not new results individually.

## Selection decision and strengthening

A symmetric finite-to-infinite transfer would be immediate and would not address the source's main difficulty. Estimating unknown drift from positional correlations appears more involved. The insertion-only submodel instead yields a direct obstruction in the requested direction: increasing sequence availability does not prevent prefix information from being concentrated in one ancestral family.

The initial concrete result used `p=3/4`, `s=1/64`, and inverse fourth moments. It was strengthened to arbitrary integer moment order and then to a family of fixed strictly subthreshold channels with necessary exponents arbitrarily close to one. The lower bound covers arbitrary algorithms and randomized decisions, even when all mutation parameters and the four internal clade trees are given.

## Open remainder

- Matching or sharper bounds for a fixed channel.
- Positive reconstruction results with an explicit threshold margin and restricted imbalance.
- Extension of the obstruction to strictly positive deletion probability.
- Arbitrary-depth infinite-prefix reconstruction.
- Whether independent replicate loci or additional sequence windows restore short-prefix guarantees.

No broad optimal sample-complexity characterization is claimed.
