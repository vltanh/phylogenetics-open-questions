# Source and prior-work audit

Audit date: November 29, 2026 (client date).

## Exact original scope

- `habib2024.6`, *Tree characterization, compatibility and reconstruction*.
- Habib et al., *Terraces in species tree inference from gene trees* (2024).
  https://doi.org/10.1186/s12862-024-02309-z
  Primary full text: https://pmc.ncbi.nlm.nih.gov/articles/PMC11533290/
- Definition 5 requires complete common-label inputs and at least four retained
  leaves in **each** input. The conclusions maximize the sum of retained sizes.
- The input tree convention for the quartet problem is unrooted. The paper's
  separate extra-lineage variant is rooted. This package treats the quartet
  definition, preserving that distinction.

## Prior literature actually used

1. Chauve, Jones, Lafond, Scornavacca and Weller, *Constructing a Consensus
   Phylogeny from a Leaf-Removal Distance*, SPIRE 2017, corrected full manuscript
   https://arxiv.org/pdf/1705.05295 (v3, 9 July 2019).
   Section 2 explicitly assumes uniquely labelled rooted binary trees. Theorem 1
   gives rooted AST-LR/LR-Consensus NP-hardness. Their rooted median equivalence
   and known two-input MAST case are credited, not rediscovered here.
2. Chen, Ueta, Li and Wang, *Computing a Consensus Phylogeny via Leaf Removal*,
   J. Comput. Biol. 27(2):175–188 (2020), DOI 10.1089/cmb.2019.0269.
   https://pubmed.ncbi.nlm.nih.gov/31638413/
   https://scholars.cityu.edu.hk/en/publications/computing-a-consensus-phylogeny-via-leaf-removal-2/
   Corrects an earlier parameterized algorithm and supplies rooted ILP models.
   We do not reuse the flawed original algorithm or claim the rooted hardness
   as new. The available primary author/institutional abstracts were read.
3. Buneman, *The Recovery of Trees from Measures of Dissimilarity* (1971).
   https://homepages.inf.ed.ac.uk/opb/homepagefiles/phylogeny-scans/manuscripts.pdf
   Standard split/hierarchy background. The all-size reduction is proved in
   literal cluster and split operations, without an assumed decoding oracle.

## Repository exclusion search

The initial audit inspected all 285 PRs in all states, the current main tree at
`0960bcc7ac47dc7e28b8be676aaefecac5665507`, and 120 previously fetched remote refs.
Exact and semantic searches included `habib2024`, `maximum kernel`, `AST-LR`,
`LR-Consensus`, `leaf-removal`, `farah2020`, and `farah2021`. No earlier attempt
on this exact kernel problem was found. PR #280 on shared-MSC-length terraces
is a distinct likelihood/branch-length problem and is not reused.

The general session excluded previously attempted split decomposition,
decisiveness, lasso, minimum triplet-cover, deterministic split-consensus and
bounded-oracle reconstruction questions. See `SELECTION.tsv` for the compact
question audit. Warnow1994.3 was screened and parked because no credible new
result improving its exact n,k dependence was established.

## Search phrases and novelty boundary

Both search systems were used, including:

- `Habib 2024 species tree terraces kernel maximum leaves`
- `phylogenetic consensus leaf removal median complexity`
- `"leaf-removal distance" consensus NP hard`
- `"unrooted" "LR-Consensus"`
- `"unrooted" "AST-LR"`
- `"maximum kernel" "terrace" phylogenetic`
- `"AST-LR" unrooted anchors`

The broad leaf-removal optimization programme is already in the literature.
The proposed contribution is an explicit exact transfer to the original
unrooted retained-floor kernel, its guaranteed-feasibility hardness, and a
reviewable literal proof package. Failure to find an identical transfer is not
a guarantee of publication priority. Independent specialist review is pending.

Final remote-name recheck: 331 branch heads were listed before publication. No branch name identified this exact question; the Pachter parametric-reconstruction branch and Delucchi split-consensus branch address different catalogue questions. Exact question-ID PR searches were repeated before publishing. This final name check supplements the earlier content/PR audit; it is not a claim that all 331 branch trees were re-read.
