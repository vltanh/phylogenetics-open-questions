# Selection and repository audit

The coordinating task requested untouched theoretical entries in the
**Heuristic alignment** family, prioritizing older questions. The catalogue at
base `0960bcc7ac47dc7e28b8be676aaefecac5665507` contained 155 theoretical rows
in this family. Work was split by era among parallel agents; this package's
agent screened the 1997–2005 period.

## Existing work excluded

All fetched remote branches and their changed-file history were searched. The
alignment research ledgers and the detailed prior selection record in
`origin/research/muscle5.2-certified-column-coverage` were inspected. This exposed
work not visible on `main` or in the catalogue's empty draft cells.

- `shibuya1997.1`, `dialign-t.1`, and `probcons.2` already have research packages.
- `shibuya1997.2` and `.3` were previously screened against parametric k-best,
  affine-state and alignment-polytope literature. They were excluded.
- `probcons.10` had already been screened for weighted posterior aggregation and
  generic marginal bounds. A newly considered min-cut reliability conversion
  was stopped as soon as that prior record was found; it is not packaged here.
- `lee2002.3` and `wang2005-alignment.2` had previous incomplete source audits.
  Neither was reopened. The latter concerns batching nonoverlapping EGMA moves;
  the present `.1` concerns enlarging the set of moved rows.
- `dialign2.2` has the requested GABIOS-LIB implementation in later primary work.
  `dialign2.3` has direct exact branch-and-cut work by Lenhof, Morgenstern and
  Reinert (1999). These are literature resolutions of the specified algorithmic
  directions, not new results claimed in this package.

## New alternatives examined

`cao2005.1` asks whether beam-through alignment is independent of its source
sequence pair. DOI, IEEE, author/title and later implementation searches found
the original abstract and a later technical excerpt, but not the full 2005
algorithm. A source-specific invariance counterexample could not be justified.
It was parked without inventing an algorithm or publishing a substitute model.

`wang2005-alignment.1` had no directory, commit-path result or exact-row PR at
selection. A connector search for the exact quoted ID across all PR states again
returned no results before this package was prepared. The known `.2` audit is a
different question. Existing Berger refinement research was read and credited;
its four-symbol score-cone theorem does not cover the metric, arbitrary-row and
arbitrary-length statement here.

The current result was first derived for singleton rows, then strengthened to
every common sequence length using actual displaced-residue counts. Independent
agents verified the frozen-profile interpretation and checked the broader result
with a separate unpruned dynamic program. The singleton counting layer is
retained as a checked attaining-witness calculation, not a second question.

## Decision

Publish one **Partial** package for `wang2005-alignment.1`. Its exact neighborhood
formula is complete for the stated family; no claim is made that the general
design request or EGMA itself has been settled. Search failure is never treated
as proof of novelty or evidence that a problem is unsolved.
