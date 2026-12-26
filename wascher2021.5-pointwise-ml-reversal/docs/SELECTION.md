# Selection and stopped routes

Review date: 29 November 2026. Catalogue base:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Selected question and exact scope

`wascher2021.5` asks whether species-tree ML from directly observed gene
trees has error no worse than ML from finite multilocus alignments. The
source is Wascher and Kubatko (2021), DOI
[10.1093/sysbio/syaa039](https://doi.org/10.1093/sysbio/syaa039); the catalogue
locates the comparison on pages 19--20 of the manuscript.

The selected contribution is an arbitrarily strong **pointwise** reversal
inside an actual four-species MSC with a common JC69 observation channel.
The genealogy data include branch lengths, and the candidate family contains
two fully specified species trees. Exact compatible-support probabilities
give the genealogy error, while strict contraction of constant-site
probabilities gives the alignment comparison. This supplies a concrete
boundary to the proposed information argument.

This is a partial answer to the catalogue question. It does not settle ML
that separately profiles unrestricted nuisance parameters over the entire
species-tree space. Average-risk information dominance and its symmetric
specializations are standard decision-theoretic background, not claimed as
new discoveries.

## Repository overlap screen

Targeted searches of open and closed PRs found no existing `wascher2021.5`
package. PR
[#103](https://github.com/vltanh/phylogenetics-open-questions/pull/103)
addresses `wascher2021.1` and `.4` through multilocus likelihood consistency
and error bounds. Those results are not reworked here. This PR changes only
the present question directory.

The original publisher abstract, catalogue wording, and Wascher's dissertation
were available. Access to the original full article/preprint was blocked;
the draft records that source limitation rather than inventing a precise
interpretation of its nuisance-parameter convention.

## Routes stopped before this question

The agent first checked two older PoMo questions:

- `schrempf2016.5`: error-aware PoMo leaf likelihoods already occur in
  BadTrIP, De Maio et al. (2018),
  [10.1371/journal.pcbi.1006117](https://doi.org/10.1371/journal.pcbi.1006117).
  The affine beta-binomial construction and its moment-identification
  ingredients also have earlier literature. Polynomial coefficient reuse
  alone would have been a routine adaptation.
- `schrempf2016.6`: Mikula and Vogl (2024),
  [10.1016/j.tpb.2024.03.005](https://doi.org/10.1016/j.tpb.2024.03.005),
  already provide the relevant finite sample expansions for changing
  effective population size. A new terminal wrapper did not justify a paper.

For the selected question, a generic finite-channel counterexample was also
insufficient. The paper uses the same genuine JC69 channel in both hypotheses
and the full timed MSC genealogy experiment. The exact error calculation and
arbitrary finite multilocus construction are the principal new content.

Parallel agents handled `smrt.3` and `svdquintets.1`; their work is packaged
separately. The novelty check is targeted rather than exhaustive, and the
original authors have not reviewed this draft.
