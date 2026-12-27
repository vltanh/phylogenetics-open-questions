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

## Scope

On the root-trapping diamond, the stochastic K2P and K3P images require strictly positive transition entries. Suppression strictly enlarges these models. The edgewise continuous-time K2P image requires v > u². The edgewise continuous-time K3P image is the full strict stochastic K3P region and can exceed the single-edge rate region. JC suppression preserves the model for internally rooted two-exit regions with ordinary single-edge suppression.

The stochastic diamond refutes universal equality for K2P and K3P. The JC argument allows connected exteriors under explicit rooting and single-edge suppression hypotheses. Counting boundary vertices alone permits a contraction of degree four. The paper gives an example and leaves more general suppression conventions open.
