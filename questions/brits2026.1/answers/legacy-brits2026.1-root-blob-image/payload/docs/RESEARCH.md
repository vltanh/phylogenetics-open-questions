# Selection and prior-work audit

Audit date: 29 November 2026. This records the search performed, not a claim of
exhaustive publication priority.

## Repository screening

The task screened 128 catalogue entries in **Topological and parametric
identifiability**, then checked the checkout, history, 308 remote refs, and
286 all-state PRs. The base checkout was
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

The branch-directory audit for `brits2026.1` returned no matches. Searches of PR
titles and bodies used the question ID, paper title, author names, root trapping,
root blobs, splittability, K2P/K3P and subdivision terminology. Immediately before
packaging, the GitHub all-state PR search for the exact question ID again returned
zero hits.

Relevant exclusions:

- [PR #15](https://github.com/vltanh/phylogenetics-open-questions/pull/15),
  `ane2024.1`: root-blob quartet positivity in a coalescent genealogy model.
  It is not the displayed-tree substitution model or the exact edge-image question.
- [PR #217](https://github.com/vltanh/phylogenetics-open-questions/pull/217),
  `eriksson2004.6`: homogeneous binary subdivision closure using powers of one matrix.
  Its model and approximation question differ from arbitrary four-state Kimura edges.
- `brits2026.4`: the higher-level trinet-inequality route overlaps the exact Kimura
  collisions below and was not treated as new.
- Many older identifiability entries already had work, including covarion and
  gamma-rate identifiability, the Evans–Warnow rate problem, finite-block and
  independent switching, and equal-input invariants. Those tracks were excluded.

The oldest remaining tractable affiliation and converse questions were developed
in parallel. This newer question was chosen as a third independent track because
an exact image theorem and explicit counterexamples offered a short, testable route.

## Primary literature checked

1. **Brits, Holtgrefe, van Iersel and Martin**, *On Tree-Network Distinguishability
   and Full Identifiability of Phylogenetic Networks*,
   [arXiv:2607.12919v3](https://arxiv.org/abs/2607.12919v3), 25 August 2026.
   The actual v3 PDF was read. Pages 7–8 define the displayed-tree Fourier map
   directly on a semi-directed graph and state the restricted edge domain.
   Page 20 defines two-sub-blobs and asks whether Lemma 5.1(i)'s equal closures
   can be upgraded to equal images. We use the expressly stated nontrivial
   eigenvalue bounds `(0,1)`. Positive definiteness plus a nonidentity condition,
   on their own, would not imply that every nontrivial eigenvalue is below one.
   The paper's later continuous-time wording is distinguished from its literal
   stochastic domain; the draft treats both interpretations separately.

2. **Seth Sullivant**, *Phylogenetic Network Models as Graphical Models*,
   *Bulletin of Mathematical Biology* **88** (2026), 136,
   [DOI:10.1007/s11538-026-01695-3](https://doi.org/10.1007/s11538-026-01695-3).
   [Primary full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC13364925/).
   Definition 3.10 defines splittability; Proposition 3.12 establishes it for
   open equivariant models whose transition entries are all positive. The
   stochastic boundary witness lies outside that hypothesis. We do not claim
   to refute the open-model theorem or to invent its splitting argument.

3. **Marta Casanellas, Jesús Fernández-Sánchez and Jordi Roca-Lacostena**,
   *Embeddability and rate identifiability of Kimura 2-parameter matrices*,
   *Journal of Mathematical Biology* **80** (2020), 995–1019,
   [DOI:10.1007/s00285-019-01446-0](https://doi.org/10.1007/s00285-019-01446-0),
   [author repository](https://upcommons.upc.edu/bitstreams/c644f9df-2f7e-4f4f-8ede-5e6af8ad532a/download).
   The positive-eigenvalue K2P embedding/rate criterion is prior work. The
   draft's additional claim is the diamond's **strict** effective rate gap and
   its exact attainable image, not a new classification of K2P embeddability.

4. **Motoo Kimura**, *A simple method for estimating evolutionary rates of base
   substitutions through comparative studies of nucleotide sequences*,
   *Journal of Molecular Evolution* **16** (1980), 111–120,
   [DOI:10.1007/BF01731581](https://doi.org/10.1007/BF01731581).
   The standard K2P generator dictionary is background.

5. **Alec Kriebel**, *Exact Tree–Theta-Trinet Collisions under the Kimura 2- and
   3-Parameter Models*, 2026,
   [author page](https://aleckriebel.com/research/exact-kimura-tree-network-collisions/),
   [DOI:10.5281/zenodo.22136869](https://doi.org/10.5281/zenodo.22136869).
   These strict-interior collisions concern a three-attachment theta trinet.
   The present two-attachment diamond is tree-like; the question is which
   effective edge channels its image contains. The earlier source version's
   broad K2P separation claim is not relied on.

## What is claimed, and what remains open

Immediately before publication, the all-state PR audit was refreshed through
PR #381 (120 most recently created PRs, overlapping the initial complete audit).
No additional attempt on this question or the two other selected question IDs
was found; the only selected-ID matches were this session's PRs #290 and #296.

The exact stochastic image of the diamond is its strict-entry domain, with
explicit family-preserving rational lifts and an observable obstruction that
allows every pendant parameter to change. The continuous-time K2P image is
exactly the strict rate cone. Root location and the literal polynomial model
are part of the check; the direct semi-directed core channel is not silently
assumed to split into two admissible root arms.

The complete diamond image classifications are accompanied by a general finite-path
lift: JC suppression preserves the whole model for every actual root two-blob
with exactly two boundary edges, at arbitrary level. Sullivant Propositions 5.6–5.7
provide the attachment-marginal factorization and leave exact equality open; the
new rational compensation replaces the limiting construction in this JC case.
The finite-path algebra is formalized, while the arbitrary-graph interpretation
is explicitly recorded as a paper-level application.

The broader source definition of two-sub-blobs counts boundary vertices, not
boundary edges, and does not automatically supply this decomposition. General JC
equality for that broader class, arbitrary blob-image classification, continuous-time
K3P, and shared-generator or clock models remain open. The original catalogue
question remains **Partial**.

No prior statement of these exact diamond image criteria was located in the
checked primary sources and targeted searches. The package invites mathematical
and publication-priority review rather than asserting an exhaustive novelty result.
