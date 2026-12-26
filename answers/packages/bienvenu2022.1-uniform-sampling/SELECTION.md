# Selection and repository audit

Audit date: 29 November 2026 (America/Chicago).

## Priority and scope

The starting catalogue contains 211 entries in **Network structure and enumeration**, including 200 marked theoretical. This batch prioritizes:

1. **nakhleh2005-networks.1** (2005): the unresolved cluster-counting half of a long-standing counting question. A hardness theorem on a very restricted network class has broad consequences.
2. **huber2018-hierarchies.5** (online 2018; journal 2019): complete the authors' suggested extension of the binary SN-set method, deliver an implementation, and establish an optimal input-query bound.
3. **bienvenu2022.1** (2022 restatement of earlier questions): turn the published positive recurrence and constant-fibre encoding into an explicit exact sampler.

Each question has its own directory, draft paper, formal proof sources, validation, and submission package. The problem-specific literature audit is in `PRIOR_WORK.md`.

## What was searched

- Main at commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`: the complete recursive tree (1,525 entries; 69 top-level directories), `questions.tsv`, `drafts.tsv`, and relevant existing papers/READMEs.
- All 287 pull requests numbered 1–287, open and closed: titles, bodies, and head branch names. The initial inventory contained 286; the final recheck included unrelated PR 287.
- All 307 branches in the initial paginated branch inventory. Branch names and their relationship to PR heads were checked, including branches without a PR.
- Exact catalogue IDs and broader terms: softwired/soft-wired cluster counting or enumeration; SN-sets, closed sets and lowest stable ancestors; uniform sampling of tree-child networks.
- Nearby main directories `bienvenu2022.2-tree-child-ranking-counts` and `bienvenu2022.3-ancestral-lineage-limit` were read. They treat fixed-network ranking counts and ranked-network ancestral laws, respectively.
- Targeted primary-literature searches, the original question passages, published follow-ups, and recent preprints; details and dates are recorded per question.

No prior repository attempt on the three selected questions was found in this search. The broad cluster search did find PR 264, but it studies relabelled multiset RF moments, not softwired cluster counting. The nearby Bienvenu work does not provide an unranked-network sampler.

## Examples excluded before starting

| Question | Reason excluded |
|---|---|
| `gusfield2004-fine.1` | The galled-tree site-consistency question has a literature answer: Asano, Evans, Uehara and Valiente (2006), *Site Consistency in Phylogenetic Networks with Recombination*. |
| `gambette2009.1` | Already approached in [PR 50](https://github.com/vltanh/phylogenetics-open-questions/pull/50). |
| `cardona2020.3` | Already approached in [PR 12](https://github.com/vltanh/phylogenetics-open-questions/pull/12). |
| `docker2019.1` | Already approached in [PR 28](https://github.com/vltanh/phylogenetics-open-questions/pull/28). |
| `bienvenu2022.2`, `bienvenu2022.3` | Existing main-branch directories, read as nearby work and left unchanged. |
| `lindeberg2025.4` | Already approached in [PR 29](https://github.com/vltanh/phylogenetics-open-questions/pull/29). |
| `docker2026.3` | Already approached in [PR 22](https://github.com/vltanh/phylogenetics-open-questions/pull/22). |

The audit records what was inspected; it is not a guarantee that every unpublished or unindexed attempt worldwide has been located. Prior published components are credited in each paper and PR. No catalogue status is silently changed.
Publication recheck: after the initial audit, PRs 288–298 were also inspected for the selected IDs and related terminology. PR 289 is this batch's closed-set result; the other new PRs concern different questions. Main remained at the commit above. No competing attempt on either remaining selected question was found.

