# Random phylogenies: selection record

The catalogue has 74 rows in this family, including 60 theoretical questions.
Old questions with a tractable, useful result were prioritized, with distinct
agents assigned to separate questions. Each selected question receives its own
directory and PR; the results below are not bundled into this directory.

| Priority | Question | Reason |
|---|---|---|
| 1 | `tavare1984.1` | A long-standing quantitative information question. Published 1982/1996 work is partial; certified numerical information bounds can improve on approximate comparisons. |
| 2 | `steel2012.1` | Root inference under general beta-splitting models: an exact posterior algorithm and structural characterization are useful for arbitrary tree sizes. |
| 3 | `choi2020.1` | A short route to a complete all-order distance comparison, with an independent exact identity. This directory. |
| Audit correction | `choi2020.2` | The original source's six-leaf distributions already contradict the literal universal log-concavity conjecture. Credit the source and preserve the remaining cases. |

## Excluded before publication

- `lambert2013.1`: already developed in repository PR #32, Kingman mixture obstruction.
- `mckenzie2000.1`: already developed on `research/statistics-random-20261129`.
- `yule1925.2` and `.3`: prior screening in that branch's
  `mckenzie2000.1-cherry-uncertainty/SOURCES.md`, including catastrophe literature
  and limitations of a generic PGF argument. Fresh exploratory work was stopped
  and left out of this PR once that history was discovered.
- `aldous1996.2`: the same prior screening record explicitly considered group
  elimination. A promising new line was not published in this batch, to honor
  the instruction to avoid previously approached questions.
- `ewens1972.1`: prior screening plus exact conditional enumeration literature;
  a mere pushforward of the Ewens formula would not be a useful new result.

For `tavare1984.1`, no previous repository attempt was found. Its published
partial answer must be credited in its PR.

The separately recorded root and information drafts have their own formal
scope and review status. This selection record makes no mathematical claim
about their completion.

This is a historical selection record. The ongoing integration review on
December 1, 2026 verified this package locally; see docs/VERIFICATION.md.
Its historical catalogue/branch counts do not describe the current repository.
