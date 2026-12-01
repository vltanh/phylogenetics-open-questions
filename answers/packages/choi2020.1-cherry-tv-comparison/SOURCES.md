# Source and novelty audit

Audit updated December 1, 2026. Status: **Claimed**, complete unpublished answer;
local kernel verification passed, with human expert review outstanding.

## Original question and established results

1. K. P. Choi, A. Thompson, T. Wu (2020), *On cherry and pitchfork distributions
   of random rooted and unrooted phylogenetic trees*, TPB 132, 92-104.
   [DOI](https://doi.org/10.1016/j.tpb.2020.02.001);
   [accepted manuscript](https://ueaeprints.uea.ac.uk/id/eprint/74353/2/unrooted_TPB_Rev_20200120.pdf).
   Section 6 (manuscript p.24) explicitly asks for the YHK/PDA TV comparison.
   Eq. (38) and the proof of Proposition 8 give the YHK transition;
   Section 3 gives the unrooted PDA transition. Table 1 and Proposition 6
   contain the mean formulas used here. Theorem 9 solves the PDA distance
   exactly; Proposition 8 proves that the YHK distances decrease.
2. T. Wu, K. P. Choi (2016), *On joint subtree distributions under two
   evolutionary models*, TPB 108, 13-23.
   [Author preprint](https://arxiv.org/abs/1508.03139);
   [accepted manuscript](https://ueaeprints.uea.ac.uk/id/eprint/55603/1/Pattern_stat_TPB_final.pdf).
   This establishes the rooted recurrences and cherry log-concavity.
3. K. P. Choi, G. Kaur, T. Wu (2021), *On asymptotic joint distributions of
   cherries and pitchforks for random phylogenetic trees*.
   [DOI](https://doi.org/10.1007/s00285-021-01667-2);
   [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC8460594/).
   The urn approach gives joint strong laws and central limit theorems.
   A central limit theorem does not itself establish a total-variation
   comparison between two finite distributions. This follow-up was not
   found to contain the present finite-order comparison.

## Search coverage

Both available web search engines were used. Queries included:

- `"cherry distributions" "total variation" conjecture proof`
- `"rooted and unrooted" "total variation" YHK proof`
- `"cherry distributions" "coupling" total variation`
- `"YHK" "variation" "rooted" 2024 2025 2026`
- `"Choi" "Thompson" "Wu" "conjecture" cherries`

No later resolution of this exact comparison was found. This is targeted
literature evidence, not a proof of originality. The paper deliberately credits
the recurrences, moment formulas, and known asymptotic results.

## Repository search

Repository `vltanh/phylogenetics-open-questions`, main revision
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

- Read the complete Random phylogenies family in `questions.tsv`.
- Fetched 308 remote refs and searched all reachable path history.
- Searched every remote ref's Markdown content for question identifiers and
  relevant descriptions, excluding Lean dependency directories.
- Searched GitHub PRs in all states for `choi2020`; result: no matches.

No earlier mathematical work, proof attempt, or screening note for
`choi2020.1` was found. Earlier work on `mckenzie2000.1` concerns uncertainty
in cherry-count tests, a different question. Prior Yule/Aldous screening
notes led to excluding those candidates; see `SELECTION.md`.

## Proof review

A separate agent checked the root-suppression coupling, model definitions,
boundary orders n=4,5, published means, and strict polynomial comparison.
The implementation independently enumerates nonplane tree shapes, assigns
exact YHK/PDA weights, and suppresses the root. The all-order proof does not
depend on those computations. Formal source copying and metadata are checked
by `checks/audit.py`; actual elaboration, both kernels, and exhaustive axiom
dependencies have now been checked separately (see docs/VERIFICATION.md).

## Integration source review (December 1, 2026)

The original published PDF, Section 6, p.104, asks whether numerical evidence
that the YHK rooted/unrooted cherry distance is bounded above by the PDA
distance can be established analytically; this would identify the YHK limit
as zero. The present strict inequality answers that literal theoretical
question for every n >= 4, and separately proves convergence to zero.
The neighboring pitchfork conjecture is a separate question (`choi2020.2`).

Primary source: [Choi--Thompson--Wu (2020)](https://doi.org/10.1016/j.tpb.2020.02.001),
Sections 3--5 and 6, p.104. Published PDF SHA-256:
`ab9b1b58ce82045892d661a33d144d385b9c1d0bdf25db17a890328498cddb14`.
The cherry transitions have birth coefficient (n-2c)/d at cherry count c,
with d=n for YHK, d=2n-1 for rooted PDA, and d=2n-3 for unrooted PDA.
The formal index is k=c-1; rooted laws start at n=2 with one cherry and
unrooted laws at n=4 with two. Thus these are the published probability
recurrences, with no comparison or moment formula added as a hypothesis.
Identification with the published random-tree processes is credited
background; raw graph processes are outside the formalization.

Fresh searches for cherry/YHK/rooted/unrooted/total-variation comparisons
and review of the [2021 urn follow-up](https://pmc.ncbi.nlm.nih.gov/articles/PMC8460594/)
found no published proof of this exact all-order comparison. The follow-up
develops limit laws, rather than the finite-distance comparison. This is
bounded screening, not a guarantee of originality. The imported PR package
map associates only #313 with `choi2020.1`; source/canonical duplicates are
provenance copies, and #315 concerns the different pitchfork question.
