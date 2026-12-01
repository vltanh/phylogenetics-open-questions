# Selection and literature audit

Audit date: November 29, 2026 (America/Chicago). Starting main commit:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Category screen

The exact family `Full likelihood and Bayesian inference` has 84 theoretical
rows. The initial audit inspected all 286 available pull requests, 309 local
refs, and 9,879 unique historical text/source blobs, followed by semantic
cross-category checks. These counts describe the audited snapshot, not a claim
that no later work can appear.

| Question | Evidence | Decision |
| --- | --- | --- |
| `ane2007.1` | [PR #116](https://github.com/vltanh/phylogenetics-open-questions/pull/116), concentration hyperprior | Already worked; excluded |
| `liu2008.1` | [PR #123](https://github.com/vltanh/phylogenetics-open-questions/pull/123), corrected integration | Already worked; excluded |
| `snapp.2` | [PR #119](https://github.com/vltanh/phylogenetics-open-questions/pull/119), mutation omission | Already worked; excluded |
| `alanzi2017.1` | [PR #248](https://github.com/vltanh/phylogenetics-open-questions/pull/248), unrooted MDC | Already worked; excluded |
| `alanzi2017.2` | Semantic alias of `allman2018-splits.3`, [PR #16](https://github.com/vltanh/phylogenetics-open-questions/pull/16) | Dropped after cross-category audit; no new package |
| `jones2014.3` / `jones2017.3` | Repeated form of the same expert-prior question; no substantive package found | One package only, under the earlier question |
| `wu2016.1` | No same-question package found after semantic comparison to coalescent-history and sequence-pruning work | Parallel project; bounded-parameter exact algorithm prioritized first |
| `ane2007.6` | Direct pairwise Gibbs projectivity obstruction relates to established exponential-family projectivity theory | Parked; no claim of a new general projectivity theorem |

The six-taxon example demonstrates why exact identifier search alone is not
enough. The audit was expanded to semantic aliases before any new PR was opened.
`ane2007.4` and `.5` occur as undeveloped candidates in PR #123; they were not
selected because a substantive novelty distinction was less clear than for the
two delivered directions.

## Why these problems first

The exact coalescent-likelihood question has the clearest direct algorithmic
impact. The expert-prior question dates to 2014 and admits an arbitrary-size
characterization plus exact computation, with a narrow and explicit remaining
modeling gap. The broad literature status of the latter is **partially answered**,
not untouched.

## Primary sources checked

1. Jones (2014), *Species delimitation and phylogeny estimation under the
   multispecies coalescent*, [doi:10.1101/010199](https://doi.org/10.1101/010199).
   The exact request and location are retained in the catalogue. Full preprint
   retrieval was unavailable from several mirrors; the subsequent original-author
   note below directly addresses the same request.
2. Jones (2017), *Algorithmic improvements to species delimitation and phylogeny
   estimation under the multispecies coalescent*,
   [doi:10.1007/s00285-016-1034-0](https://doi.org/10.1007/s00285-016-1034-0).
3. Jones (2015/2016), *Specifying expert priors for species delimitation*,
   [author-hosted note](https://indriid.com/2016/2016-04-18-priors-pairs.pdf).
   Read in full. It supplies an existing spanning-tree-product construction and
   acknowledges changed pairwise marginals. The present correction addresses
   exact calibration on a fixed forest; it is not a claim that the note was wrong
   about being unnormalized or about its induced probabilities.
4. Galvin and Thanh (2013), *Stirling numbers of forests and cycles*,
   [doi:10.37236/3170](https://doi.org/10.37236/3170), especially the forest counts.
   These counting identities are credited prior results.
5. Sukumaran, Holder and Knowles (2021), *Incorporating the speciation process
   into species delimitation*,
   [primary article](https://pmc.ncbi.nlm.nih.gov/articles/PMC8118268/).
   DELINEATE incorporates known species identities and a speciation process; this
   differs from exactly matching arbitrary soft probabilities on an elicitation
   forest. No claim is made to replace its biological model.

Searches included the original question titles, author and software names,
"expert priors species delimitation", "pairwise probabilities partitions",
"clustering prior forest marginals", and "graphical Stirling numbers forest".
Both search engines and author/publisher sources were used. No prior publication
of this exact species-delimitation calibration package was found, but absence
from these searches is not proof of novelty.

## Result boundary

The universal graph characterization is an elementary equality-consistency
fact, and the finite-fiber lift is a standard probability construction. The
package's value is a coherent, explicit prior, exact calibration, implementable
sampler, and formal draft in the direction requested. It does not solve general
dense marginal feasibility, determine the biologically best completion law, or
establish a ready-made modification of STACEY's joint tree prior.

Source review and mathematical checks are recorded separately from compilation.
The user explicitly allowed no Lean compilation; no toolchain/kernel success is
inferred from the existence of proof scripts.
