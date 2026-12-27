# Ancestral reconstruction: selection and prior-work audit

Audit date: 29 November 2026 (America/Chicago). Repository baseline:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

The selection used the exact family **Ancestral state and sequence reconstruction**
in `questions.tsv`, with `kind=theoretical`. The catalogue is not a complete record
of prior attempts: several relevant open pull requests have not been merged into it.
The audit therefore inspected the current main tree, all 309 fetched remote refs,
the filenames in all 853 reachable commits, relevant commit messages, and all-state
GitHub PR searches by question identifiers and topic. These counts describe this
snapshot, not a permanent claim about the repository.

## Existing repository work excluded

| Question | Existing work | Decision |
| --- | --- | --- |
| `maddison1995.1` | PR #127; `maddison1995.1-edge-reconstruction-laws/` | Excluded. |
| `zhang2010.1` | PR #141; `zhang2010.1-comb-star-limits/` | Excluded. |
| `moutet2025.2` | PR #145; `moutet2025.2-affine-deletion-cone/` | Excluded. |
| `roch2021.1` | PR #26; `roch2021.1-critical-fitch-reconstruction/` | Excluded. |
| `gascuel2010.3` | `gascuel2010.3-uniform-short-edge-reconstruction/` on a remote research branch | Excluded. |
| `gascuel2010.1` | Earlier selection audit in PR #145 found a prior proof in Heyang Li's Canterbury report | Excluded; no new monotonicity result claimed. |
| Herbst/Fischer and Steel questions with existing draft entries | Existing Fitch extremal, support-budget, depth-discount, and ancestral-reconstruction directories | Excluded. |
| `patro2012.1` | `patro2012.1-minimum-flips/` | Excluded. |

Relevant PR URLs:
[127](https://github.com/vltanh/phylogenetics-open-questions/pull/127),
[141](https://github.com/vltanh/phylogenetics-open-questions/pull/141),
[145](https://github.com/vltanh/phylogenetics-open-questions/pull/145),
[26](https://github.com/vltanh/phylogenetics-open-questions/pull/26).

## Published work affecting older priorities

- `yang1995.1`: the requested test for excess convergent/parallel amino-acid changes
  was subsequently developed by Zhang and Kumar (1997), *Detection of convergent
  and parallel evolution at the amino acid sequence level*,
  [DOI 10.1093/oxfordjournals.molbev.a025789](https://doi.org/10.1093/oxfordjournals.molbev.a025789).
  The paper explicitly introduces chance-based statistical tests and applies them
  to the foregut-fermenter lysozyme example. This is a literature resolution, not
  a result produced here. The article's published abstract and author-hosted full
  paper were consulted.
- `yang1995.3`: practical branch-heterogeneous ancestral-reconstruction models with
  reduced parameter counts already exist. Groussin, Boussau and Gouy (2013),
  *A Branch-Heterogeneous Model of Protein Evolution for Efficient Inference of
  Ancestral Sequences*, introduces COaLA specifically for this purpose:
  [DOI 10.1093/sysbio/syt016](https://doi.org/10.1093/sysbio/syt016),
  [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC3676677/).
  The broad request is therefore not an untouched algorithmic target.
- `yang1995.2` asks generally for more realistic substitution models. It is an
  ongoing modeling program with substantial subsequent literature, not a precise
  unsolved theorem selected for this round.
- `arpip.6`: the probability-profile component was pursued in Jowkar's 2024
  dissertation, *Frequentist Estimation of Evolutionary History of Sequences with
  Substitutions & Indels*, [DOI 10.35662/unine-thesis-3096](https://doi.org/10.35662/unine-thesis-3096).
  The thesis record describes posterior profiles and alternative reconstructions.
  Its coverage of every part of the catalogue question was not established here;
  it is not presented as a new solution.

The earlier Li report establishes monotonicity in the parameter range recorded by
the prior repository audit. This selection log does not infer an unrestricted
all-parameter theorem from that report.

## Selected parallel investigations

1. `yang2011.1` (2011): equal-edge complete-tree accuracy comparisons. The aim is
   an exact characterization or counterexample, with the finite-height statement
   separated from the original paper's asymptotic motivation and from its second
   conjectured unambiguous-accuracy crossover.
2. `roch2021.2` (2021): extend the fixed-point reconstruction analysis beyond two
   states, starting with the exact three-state model. Local instability alone is
   not treated as a proof of a global reconstruction threshold.
3. `moutet2025.1` (2025): complete the authors' proposed boundary-based compression
   of all optimal marginal deletion-only reconstructions. Although newer, this
   has an explicit implementable target, O(n(b+1)) time from gap-form input.

No prior question-specific package or PR was found for these three identifiers in
the audited snapshot. Each package records its own additional primary-literature
searches, theorem scope, failed approaches, and remaining work. This is a documented
search, not a guarantee of exhaustive novelty or specialist peer review.

Each selected question is delivered in its own directory and PR. Published
results, conjectured extensions, and source-reviewed uncompiled Lean drafts are
identified separately. No external Palomar submission or acceptance is claimed.
